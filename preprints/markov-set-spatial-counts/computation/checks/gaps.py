"""Exact deterministic center for the Markovian set process (MO 102188).

A state contains the numbers of nonsurviving marks in each successive gap
among the current surviving births, ordered from left to right. Insertions
of a new rank have integer multiplicity one. No continuous quadrature.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial


def births(states):
    out = Counter()
    for gaps, v in states.items():
        for i, g in enumerate(gaps):
            for a in range(g+1):
                out[gaps[:i]+(a, g-a)+gaps[i+1:]] += v
    return out


def services(states):
    out = Counter()
    for gaps, v in states.items():
        for i, g in enumerate(gaps):
            if i == len(gaps)-1:
                new = gaps[:i]+(g+1,)
            else:
                new = gaps[:i]+(g+gaps[i+1]+2,)+gaps[i+2:]
            out[new] += (g+1)*v
    return out


def layers(n):
    states = Counter({(0,): 1})
    yield states
    for i in range(1, n+1):
        states = births(states)
        if i > 1:
            states = services(states)
        assert sum(states.values()) == factorial(2*i-1)
        yield states


def ranks(gaps):
    r = 0
    for g in gaps[:-1]:
        r += 1+g
        yield r


def coefficients(states, order):
    """Unnormalized Bernstein coefficients b_j = sum_over_orders K_(m,j)."""
    t = [0]*(order+1)
    for gaps, value in states.items():
        assert sum(gaps)+len(gaps)-1 == order
        for r in ranks(gaps):
            t[r] += value
    for j in range(order):
        t[j+1] += t[j]
    return t


def mean(t, x=Q(1)):
    m = len(t)-1
    return sum(Q(s, factorial(m))*comb(m, j)*x**j*(1-x)**(m-j)
               for j, s in enumerate(t))


def variance(states):
    v = sum(states.values())
    a = sum((len(g)-1)*s for g, s in states.items())
    b = sum((len(g)-1)**2*s for g, s in states.items())
    return Q(v*b-a*a, v*v)


def spatial_covariance(states, order, x, y):
    x, y = sorted((Q(x), Q(y)))
    t = coefficients(states, order)
    acc = 0
    for g, w in states.items():
        r = tuple(ranks(g))
        a = [sum(i <= k for i in r) for k in range(order+1)]
        for j in range(order+1):
            for k in range(j, order+1):
                acc += (a[j]*a[k]*w*comb(order, k)*comb(k, j) *
                        x**j*(y-x)**(k-j)*(1-y)**(order-k))
    return Q(acc, factorial(order))-mean(t, x)*mean(t, y)
