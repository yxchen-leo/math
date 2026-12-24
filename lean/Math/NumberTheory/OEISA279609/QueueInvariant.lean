module

-- Math collection. Rebased project imports. See notices/sources.json.

public import Math.NumberTheory.OEISA279609.QueueRun
public import Math.NumberTheory.OEISA279609.Rounding

@[expose] public section

namespace A279609Queue
open A279609Table A279609Sieve A279609Replay
open ArithmeticFunction (sigma)

/-- The entry prescribed by the valuation of the current product. -/
def slot (u p : ℕ) := entry p (geom p (u.factorization p))

def roster := (List.range' 1 (2^16)).filter fun p => decide (primeBit p = 1)

theorem nodup_roster : roster.Nodup := (List.nodup_range' 1).filter _

private theorem bit_iff {p : ℕ} (hp : p ≤ 65536) : primeBit p = 1 ↔ p.Prime := by
  simp [primeBit_spec hp]

theorem mem_roster {p : ℕ} : p ∈ roster ↔ p.Prime ∧ p ≤ 65536 :=
  let aux : p ∈ List.range' 1 (2^16) ↔ 1 ≤ p ∧ p ≤ 65536 :=
    List.mem_range'_1.trans (and_congr_right fun _ => Nat.lt_succ_iff)
  List.mem_filter.trans
    ⟨fun h => ⟨(bit_iff (aux.mp h.1).2).mp (of_decide_eq_true h.2), (aux.mp h.1).2⟩,
     fun h => ⟨aux.mpr ⟨h.1.pos,h.2⟩, decide_eq_true ((bit_iff h.2).mpr h.1)⟩⟩

theorem roster_length : roster.length = 6542 :=
  let e : roster.toFinset = (Finset.Icc 1 65536).filter Nat.Prime :=
    Finset.ext fun p => List.mem_toFinset.trans (mem_roster.trans (and_comm.trans
      (Finset.mem_filter.trans (and_congr_left fun hp : p.Prime =>
        Finset.mem_Icc.trans (and_iff_right hp.pos))).symm))
  (List.toFinset_card_of_nodup nodup_roster).symm.trans
    ((congrArg Finset.card e).trans prime_count)

private theorem at_one (p : ℕ) : slot 1 p = entry p 1 := by
  simp [slot, geom]

private theorem seed_valid : ∀ k a, (seed k a).Valid
  | 0, _ => iteInduction (motive := Heap.Valid)
      (fun _ => .node (fun _ h => nomatch h) (fun _ h => nomatch h)) (fun _ => .empty)
  | k+1, a => Heap.valid_link (seed_valid k a) (seed_valid k (a+2^k))

private theorem seed_perm (k a : ℕ) :
    (seed k a).items.Perm (((List.range' a (2^k)).filter fun p =>
      decide (primeBit p = 1)).map (slot 1)) := by
  induction k generalizing a with
  | zero =>
    by_cases ha : primeBit a = 1
    all_goals simp [seed, ha, Heap.items, at_one]
  | succ k ih =>
    simpa only [seed, pow_succ, Nat.mul_two, ← List.range'_append_1,
      List.filter_append, List.map_append] using
      (Heap.items_link (seed k a) (seed k (a+2^k))).trans ((ih a).append (ih (a+2^k)))

/-- One and only one correct entry per prime in the finite range, with the
largest upper endpoint at the root of every nonempty subtree. -/
structure Represents (u : ℕ) (h : Heap) : Prop where
  valid : h.Valid
  entries : h.items.Perm (roster.map (slot u))

theorem initial_represents : Represents 1 initialHeap :=
  ⟨seed_valid 16 1, seed_perm 16 1⟩

theorem Represents.size {u : ℕ} {h : Heap} (hr : Represents u h) :
    h.items.length = 6542 :=
  hr.entries.length_eq.trans (by simp only [List.length_map, roster_length])

theorem Represents.present {u p : ℕ} {h : Heap} (hr : Represents u h)
    (hp : p ∈ roster) : slot u p ∈ h.items :=
  hr.entries.mem_iff.mpr (List.mem_map_of_mem hp)

theorem Represents.contains {u : ℕ} {h : Heap} (hr : Represents u h)
    {x : Entry} (hx : x ∈ h.items) : x.p ∈ roster ∧ slot u x.p = x :=
  (List.mem_map.mp (hr.entries.mem_iff.mp hx)).elim
    fun _ hq => hq.2 ▸ ⟨hq.1, rfl⟩

theorem slot_same {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    slot (u*p) p = entry p (p * (slot u p).s + 1) := by
  simp [slot, entry, Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization, geom]

theorem slot_other {u p q : ℕ} (hu : 0 < u) (hp : p.Prime) (hne : q ≠ p) :
    slot (u*p) q = slot u q := by
  simp [slot, Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization, Ne.symm hne]

theorem slot_divides {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    (slot u p).s ∣ sigma 1 u :=
  (A279609Rounding.update hu hp).1

theorem slot_prime (u p : ℕ) : (slot u p).p = p := rfl

private theorem remove_key {u p : ℕ} {ts : List Heap} {ps : List ℕ}
    (hr : (Heap.node (slot u p) ts).items.Perm (ps.map (slot u)))
    (hp : p ∈ ps) : (Heap.pairs ts).items.Perm ((ps.erase p).map (slot u)) := by
  rw [Heap.items] at hr
  exact (Heap.items_pairs ts).trans (hr.trans ((List.perm_cons_erase hp).map (slot u))).cons_inv

theorem Heap.valid_pop {x : Entry} {ts : List Heap} (hv : (Heap.node x ts).Valid) :
    (Heap.pairs ts).Valid :=
  match hv with | .node _ hs => Heap.valid_pairs hs

/-- Popping a known root leaves precisely the other keys. -/
theorem pop_spec {u p : ℕ} {ts : List Heap} (hr : Represents u (.node (slot u p) ts))
    (hp : p ∈ roster) :
    (Heap.pairs ts).Valid ∧
    (Heap.pairs ts).items.Perm ((roster.erase p).map (slot u)) :=
  ⟨Heap.valid_pop hr.valid, remove_key (ts := ts) (u := u) (p := p) (ps := roster) hr.entries hp⟩

/-- Only the removed key changes its valuation. -/
theorem push_spec {u p : ℕ} {h : Heap} (hu : 0 < u) (hp : p ∈ roster)
    (hv : h.Valid) (he : h.items.Perm ((roster.erase p).map (slot u))) :
    Represents (u*p) (push (slot u p) h) :=
  let hpr := (mem_roster.mp hp).1
  let e := slot_same hu hpr
  let hmap : (roster.erase p).map (slot (u*p)) = (roster.erase p).map (slot u) :=
    List.map_congr_left fun q hq => slot_other hu hpr
      (fun eq => nodup_roster.not_mem_erase (eq ▸ hq))
  let ht : h.items.Perm ((roster.erase p).map (slot (u*p))) := hmap.symm ▸ he
  let hm : (push (slot u p) h).items.Perm (slot (u*p) p :: h.items) := by
    simpa only [push, slot_prime, e, Heap.items, List.map_nil, List.flatten_nil, List.cons_append,
      List.nil_append] using Heap.items_link (.node (slot (u*p) p) []) h
  ⟨Heap.valid_link (.node (fun _ e => nomatch e) (fun _ e => nomatch e)) hv,
    (hm.trans (ht.cons _)).trans ((List.perm_cons_erase hp).map (slot (u*p))).symm⟩

/-- No stored upper numerator reaches the stopping threshold. -/
def Stops (u : ℕ) : Prop := ∀ q ∈ roster, (slot u q).hi < cutoff.1

/-- Sufficient inequalities for a unique and certified extraction. -/
structure Wins (u p : ℕ) : Prop where
  mem : p ∈ roster
  ordered : (slot u p).lo ≤ (slot u p).hi
  above : cutoff.2 + separation ≤ (slot u p).lo
  apart : ∀ q ∈ roster, q ≠ p → (slot u q).hi + separation ≤ (slot u p).lo

theorem fixed_bounds :
    cutoff.1 ≤ cutoff.2 ∧ 0 < separation ∧ separation ≤ Q := by decide +kernel

private theorem root_mem (x : Entry) (ts : List Heap) :
    x ∈ (Heap.node x ts).items :=
  (Heap.items.eq_2 x ts).symm ▸ List.mem_cons_self

theorem exists_root {u : ℕ} {h : Heap} (hr : Represents u h) :
    ∃ q ∈ roster, ∃ ts, h = Heap.node (slot u q) ts :=
  match h, hr with
  | .empty, he => False.elim (by simpa [Heap.items] using he.size)
  | .node x ts, hn =>
    let hx := hn.contains (root_mem x ts)
    ⟨x.p, hx.1, ts, congrArg (fun y => Heap.node y ts) hx.2.symm⟩

theorem halt_of_stops {u : ℕ} {h : Heap} (hr : Represents u h) (hf : Stops u) :
    choose h = .halt := by
  obtain ⟨q,hq,ts,rfl⟩ := exists_root hr
  exact ite_eq_left (hf q hq)

theorem root_forced {u p : ℕ} {h : Heap} (hr : Represents u h) (hw : Wins u p) :
    ∃ ts, h = Heap.node (slot u p) ts := by
  obtain ⟨q,hq,ts,rfl⟩ := exists_root hr

  exact ⟨ts, congrArg (fun j => Heap.node (slot u j) ts)
    (Classical.byContradiction fun hne : q ≠ p =>
      let h := Heap.root_max hr.valid _ (hr.present hw.mem)
      let low := (hw.apart q hq hne).trans (hw.ordered.trans h)
      (Nat.lt_add_of_pos_right fixed_bounds.2.1).not_ge low)⟩

private theorem next_root {u p : ℕ} {r : Heap} (hp : p ∈ roster)
    (he : r.items.Perm ((roster.erase p).map (slot u))) :
    ∃ q ∈ roster, q ≠ p ∧ ∃ ys, r = Heap.node (slot u q) ys :=
  match r, he with
  | .empty, e => False.elim (by
    simpa [Heap.items, List.length_nil, List.length_map,
      List.length_erase_of_mem hp, roster_length] using e.length_eq)
  | .node x ys, e =>
    (List.mem_map.mp (e.mem_iff.mp (root_mem x ys))).elim
      fun q hq => ⟨q, List.mem_of_mem_erase hq.1,
        fun h => nodup_roster.not_mem_erase (h ▸ hq.1),
        ys, congrArg (fun y => Heap.node y ys) hq.2.symm⟩

/-- The observed gap uses the largest upper endpoint among *all* remaining
primes, before reinsertion. -/
structure Selected (u p q gap : ℕ) (next : Heap) : Prop where
  rival : q ∈ roster ∧ q ≠ p
  maximum : ∀ j ∈ roster, j ≠ p → (slot u j).hi ≤ (slot u q).hi
  exact_gap : gap = (slot u p).lo - max cutoff.2 (slot u q).hi
  minimum : separation ≤ gap
  next_state : Represents (u*p) next

private theorem bounds {u p q : ℕ} (hw : Wins u p) (hq : q ∈ roster) (hne : q ≠ p) :
    ¬ (slot u p).hi < cutoff.1 ∧ max cutoff.2 (slot u q).hi < (slot u p).lo ∧
    separation ≤ (slot u p).lo - max cutoff.2 (slot u q).hi :=
  let hm : max cutoff.2 (slot u q).hi + separation ≤ (slot u p).lo :=
    (max_add_add_right _ _ _).symm.le.trans (max_le hw.above (hw.apart q hq hne))
  ⟨(fixed_bounds.1.trans ((Nat.le_add_right _ _).trans
    (hw.above.trans hw.ordered))).not_gt, (Nat.lt_add_of_pos_right fixed_bounds.2.1).trans_le hm,
    Nat.le_sub_of_add_le (by rwa [Nat.add_comm])⟩

theorem emit_of_wins {u p : ℕ} {h : Heap} (hu : 0 < u) (hr : Represents u h)
    (hw : Wins u p) :
    ∃ q gap next, choose h = .emit (slot u p) gap next ∧ Selected u p q gap next := by
  obtain ⟨ts,rfl⟩ := root_forced hr hw
  obtain ⟨hv,he⟩ := pop_spec hr hw.mem
  obtain ⟨q,hq,hne,ys,ey⟩ := next_root hw.mem he
  rw [ey] at hv he
  exact ⟨q, (slot u p).lo - max cutoff.2 (slot u q).hi,
    push (slot u p) (.node (slot u q) ys),
    by simp only [choose, ey, ite_eq_right (bounds hw hq hne).1,
      ite_eq_left (bounds hw hq hne).2.1],
    ⟨hq,hne⟩, fun j hj hjp => Heap.root_max hv _
      (he.mem_iff.mpr (List.mem_map_of_mem ((List.mem_erase_of_ne hjp).mpr hj))),
    rfl, (bounds hw hq hne).2.2, push_spec hu hw.mem hv he⟩

end A279609Queue

#print axioms A279609Queue.initial_represents
#print axioms A279609Queue.Represents.size
#print axioms A279609Queue.slot_divides
#print axioms A279609Queue.pop_spec
#print axioms A279609Queue.push_spec
#print axioms A279609Queue.halt_of_stops
#print axioms A279609Queue.emit_of_wins
