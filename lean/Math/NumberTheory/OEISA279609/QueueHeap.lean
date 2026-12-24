module

public import Init.Data.List.Perm

@[expose] public section

/-! A pairing heap for the finite ordering test. Each key is an upper
numerator. Smaller primes take precedence when upper numerators coincide.
The separation test in the queue will exclude such ties at a successful removal. -/

namespace A279609Queue

structure Entry where
  hi : Nat
  p : Nat
  s : Nat
  lo : Nat

inductive Heap
  | empty
  | node (root : Entry) (children : List Heap)

namespace Heap

def items : Heap → List Entry
  | empty => []
  | node x ts => x :: (ts.map items).flatten

def link : Heap → Heap → Heap
  | empty, b => b
  | a, empty => a
  | node x xs, node y ys =>
    if y.hi < x.hi ∨ (x.hi = y.hi ∧ x.p ≤ y.p) then
      node x (node y ys :: xs)
    else node y (node x xs :: ys)

def pairs : List Heap → Heap
  | [] => empty
  | [t] => t
  | a :: b :: ts => link (link a b) (pairs ts)

inductive Valid : Heap → Prop
  | empty : Valid empty
  | node {x : Entry} {ts : List Heap} (below : ∀ y ∈ (ts.map items).flatten, y.hi ≤ x.hi)
      (sub : ∀ t ∈ ts, Valid t) : Valid (node x ts)


theorem root_max {x : Entry} {ts : List Heap} (h : Valid (node x ts)) :
    ∀ y ∈ (node x ts).items, y.hi ≤ x.hi :=
  match h with
  | .node h₁ _ => fun y hy =>
    (List.mem_cons.mp ((items.eq_2 x ts) ▸ hy)).elim (fun e => Nat.le_of_eq (congrArg Entry.hi e)) (h₁ y)

private theorem join {x y : Entry} {xs ys : List Heap}
    (hx : Valid (node x xs)) (hy : Valid (node y ys)) (hle : y.hi ≤ x.hi) :
    Valid (node x (node y ys :: xs)) :=
  match hx with
  | .node hb hs => .node
    (fun e he => (List.mem_append.mp he).elim
      (fun h => Nat.le_trans (root_max hy e h) hle) (hb e))
    (fun t ht => (List.mem_cons.mp ht).elim (fun h => h.symm ▸ hy) (hs t))

theorem valid_link : ∀ {a b : Heap}, Valid a → Valid b → Valid (link a b)
  | empty, _, _, hb => hb
  | node _ _, empty, ha, _ => ha
  | node _ _, node _ _, ha, hb =>
    iteInduction (motive := Valid)
      (fun h => join ha hb (h.elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1.symm)))
      (fun h => join hb ha (Nat.le_of_not_gt (fun e => h (Or.inl e))))

theorem items_link : ∀ a b : Heap, (link a b).items.Perm (a.items ++ b.items)
  | empty, b => by simp [link, items]
  | node x xs, empty => by simp [link, items]
  | node x xs, node y ys =>
    iteInduction (motive := fun t : Heap =>
      t.items.Perm ((node x xs).items ++ (node y ys).items))
      (fun _ => by
        simp only [items, List.map_cons, List.flatten_cons, List.cons_append]
        exact List.Perm.cons x (List.perm_append_comm
          (l₁ := y :: (ys.map items).flatten) (l₂ := (xs.map items).flatten)))
      (fun _ => by
        simp only [items, List.map_cons, List.flatten_cons, List.cons_append]
        exact (List.perm_middle (l₁ := x :: (xs.map items).flatten)).symm)

theorem valid_pairs : ∀ {ts : List Heap}, (∀ t ∈ ts, Valid t) → Valid (pairs ts)
  | [], _ => .empty
  | [t], h => h t (.head _)
  | a :: b :: ts, h =>
    valid_link (valid_link (h a (.head _)) (h b (.tail _ (.head _))))
      (valid_pairs (ts := ts) fun t ht => h t (.tail _ (.tail _ ht)))

theorem items_pairs : ∀ ts : List Heap, (pairs ts).items.Perm (ts.map items).flatten
  | [] => by simp [pairs, items]
  | [t] => by simp [pairs]
  | a :: b :: ts => by
    simpa only [pairs, List.map_cons, List.flatten_cons, List.append_assoc] using
      (items_link (link a b) (pairs ts)).trans ((items_link a b).append (items_pairs ts))

end Heap
end A279609Queue

#print axioms A279609Queue.Heap.root_max
#print axioms A279609Queue.Heap.valid_link
#print axioms A279609Queue.Heap.items_link
#print axioms A279609Queue.Heap.valid_pairs
#print axioms A279609Queue.Heap.items_pairs
