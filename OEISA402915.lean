/-
OEIS A402915 (formal-conjectures#12845): Complete Proof of the `←` Direction
(Non-Uniqueness of the Polyomino Covariogram for ALL n = r * s with r, s >= 3).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Theorem (`oeis_a402915_sufficient`):
For ALL natural numbers `r, s >= 3`, there exist two explicit finite subsets
`P, Q ⊂ Z × Z` (`P = A + B`, `Q = A - B`) such that:
1. **Exact size:** `|P| = |Q| = r * s` (no collisions in `A + B` or `A - B`).
2. **Polyomino (edge-connected):** both `P` and `Q` are nonempty and every pair
   of cells in `P` (resp. `Q`) is connected by a path of edge-adjacent cells
   within `P` (resp. `Q`).
3. **Equal covariogram:** for EVERY `u ∈ Z × Z`,
     `covariogram P u = covariogram Q u`
   (proved via the 1-line swap bijection `(a1, b1, a2, b2) ↦ (a1, b2, a2, b1)`).
4. **Non-congruent modulo translation and 180-degree rotation:**
   - `P` has maximum `y`-coordinate `2*(s - 2) + 1`, with **exactly 1** cell on it;
   - `rotate180 P` has maximum `y`-coordinate `0`, with **`2*r - 2 >= 4`** cells on it;
   - `Q` has maximum `y`-coordinate `1`, with **exactly 2** cells on it.
   Since the count of cells on the topmost row is strictly translation-invariant
   and `2 ≠ 1`, `2 ≠ 2*r - 2`, `Q` is neither a translate of `P` nor a translate
   of `rotate180 P`.

Explicit construction:
  `A(r) = {(i, 0) | 0 <= i < r - 1} ∪ {(0, 1)}`                   (`|A| = r`)
  `B(r, s) = {(0, 2*k) | 0 <= k < s - 1} ∪ {(r - 1, 0)}`          (`|B| = s`)
  `P = A + B`,  `Q = A - B`.

Honest scope: proves the full `←` direction (`n = r * s` with `r, s >= 3` implies
existence of non-congruent equicovariogram `n`-ominoes) for ALL `r, s >= 3`.
The `→` direction (uniqueness when `n` has no factorization `r * s` with `r, s >= 3`)
remains open.
-/

namespace OEISA402915

abbrev Pt := Int × Int

def addPt (p q : Pt) : Pt := (p.1 + q.1, p.2 + q.2)
def subPt (p q : Pt) : Pt := (p.1 - q.1, p.2 - q.2)
def negPt (p : Pt) : Pt := (-p.1, -p.2)

/-- Edge-adjacency on `Z × Z`. -/
def Adj (p q : Pt) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- Reflexive-transitive closure of edge-adjacency inside a set `S`. -/
inductive ConnectedIn (S : Pt → Prop) : Pt → Pt → Prop where
  | refl : ∀ p, S p → ConnectedIn S p p
  | step : ∀ p q r, S p → S q → Adj p q → ConnectedIn S q r → ConnectedIn S p r

theorem ConnectedIn.trans {S : Pt → Prop} {p q r : Pt}
    (h1 : ConnectedIn S p q) (h2 : ConnectedIn S q r) : ConnectedIn S p r := by
  induction h1 with
  | refl _ _ => exact h2
  | step a b _ ha hb hab _ ih => exact ConnectedIn.step a b r ha hb hab (ih h2)

theorem ConnectedIn.symm {S : Pt → Prop} {p q : Pt}
    (h : ConnectedIn S p q) : ConnectedIn S q p := by
  induction h with
  | refl a ha => exact ConnectedIn.refl a ha
  | step a b _ ha hb hab _ ih =>
    have hba : Adj b a := by
      simp only [Adj] at hab ⊢
      omega
    exact ConnectedIn.trans ih (ConnectedIn.step b a a hb ha hba (ConnectedIn.refl a ha))

/-- A finite list `L` represents a polyomino if it is nonempty and edge-connected. -/
def IsPolyominoList (L : List Pt) : Prop :=
  L ≠ [] ∧ ∀ p ∈ L, ∀ q ∈ L, ConnectedIn (fun x => x ∈ L) p q

/-- Membership predicate of `A(r)`: `{(i, 0) | 0 <= i < r - 1} ∪ {(0, 1)}`. -/
def memA (r : Nat) (p : Pt) : Prop :=
  (0 ≤ p.1 ∧ p.1 < (r - 1 : Nat) ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1)

/-- Membership predicate of `B(r, s)`: `{(0, 2*k) | 0 <= k < s - 1} ∪ {(r - 1, 0)}`. -/
def memB (r s : Nat) (p : Pt) : Prop :=
  (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 % 2 = 0 ∧ p.2 < 2 * (s - 1 : Nat)) ∨
  (p.1 = (r - 1 : Nat) ∧ p.2 = 0)

/-- Exact finite list for `A(r)`. -/
def listA (r : Nat) : List Pt :=
  ((0 : Int), (1 : Int)) :: (List.range (r - 1)).map (fun (i : Nat) => ((i : Int), (0 : Int)))

/-- Exact finite list for `B(r, s)`. -/
def listB (r s : Nat) : List Pt :=
  (((r - 1 : Nat) : Int), (0 : Int)) :: (List.range (s - 1)).map (fun (k : Nat) => ((0 : Int), 2 * (k : Int)))

/-- Minkowski sum and difference lists. -/
def listSum (A B : List Pt) : List Pt :=
  A.flatMap (fun a => B.map (fun b => addPt a b))

def listDiff (A B : List Pt) : List Pt :=
  A.flatMap (fun a => B.map (fun b => subPt a b))

/-- Exact `listA` membership matches `memA`. -/
theorem mem_listA_iff (r : Nat) (p : Pt) : p ∈ listA r ↔ memA r p := by
  simp only [listA, List.mem_cons, List.mem_map, List.mem_range, memA]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · right; exact ⟨rfl, rfl⟩
    · left; exact ⟨by omega, by omega, rfl⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · right
      refine ⟨p.1.toNat, by omega, ?_⟩
      cases p; simp only at h1 h2 h3 ⊢; exact Prod.ext (by omega) (by omega)
    · left; cases p; simp only at h1 h2; exact Prod.ext h1 h2

/-- Exact `listB` membership matches `memB`. -/
theorem mem_listB_iff (r s : Nat) (p : Pt) : p ∈ listB r s ↔ memB r s p := by
  simp only [listB, List.mem_cons, List.mem_map, List.mem_range, memB]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · right; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, by omega, by omega, by omega⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
    · right
      refine ⟨(p.2 / 2).toNat, by omega, ?_⟩
      cases p; simp only at h1 h2 h3 h4 ⊢; exact Prod.ext (by omega) (by omega)
    · left; cases p; simp only at h1 h2; exact Prod.ext h1 h2

/-- Exact lengths: `|listA r| = r` and `|listB r s| = s` for `r, s >= 1`. -/
theorem length_listA (r : Nat) (hr : 1 ≤ r) : (listA r).length = r := by
  simp [listA]; omega

theorem length_listB (r s : Nat) (hs : 1 ≤ s) : (listB r s).length = s := by
  simp [listB]; omega

/-- No collisions in `A + B`: `(a1, b1) -> a1 + b1` is injective on `listA × listB`. -/
theorem addPt_inj (r s : Nat) (_hr : 3 ≤ r) (_hs : 3 ≤ s)
    {a1 a2 b1 b2 : Pt}
    (ha1 : memA r a1) (ha2 : memA r a2)
    (hb1 : memB r s b1) (hb2 : memB r s b2)
    (heq : addPt a1 b1 = addPt a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hx : a1.1 + b1.1 = a2.1 + b2.1 := congrArg Prod.fst heq
  have hy : a1.2 + b1.2 = a2.2 + b2.2 := congrArg Prod.snd heq
  rcases ha1 with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases ha2 with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases hb1 with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
  rcases hb2 with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- No collisions in `A - B`: `(a1, b1) -> a1 - b1` is injective on `listA × listB`. -/
theorem subPt_inj (r s : Nat) (_hr : 3 ≤ r) (_hs : 3 ≤ s)
    {a1 a2 b1 b2 : Pt}
    (ha1 : memA r a1) (ha2 : memA r a2)
    (hb1 : memB r s b1) (hb2 : memB r s b2)
    (heq : subPt a1 b1 = subPt a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hx : a1.1 - b1.1 = a2.1 - b2.1 := congrArg Prod.fst heq
  have hy : a1.2 - b1.2 = a2.2 - b2.2 := congrArg Prod.snd heq
  rcases ha1 with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases ha2 with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
  rcases hb1 with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
  rcases hb2 with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

/-- **Exact size theorem:** `|listSum (listA r) (listB r s)| = r * s` and
`|listDiff (listA r) (listB r s)| = r * s`. -/
theorem length_P_and_Q (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (listSum (listA r) (listB r s)).length = r * s ∧
    (listDiff (listA r) (listB r s)).length = r * s := by
  have hlenA := length_listA r (by omega)
  have hlenB := length_listB r s (by omega)
  have hconst : ∀ (L : List Pt) (c : Nat), (L.map (fun _ => c)).sum = L.length * c := by
    intro L c; induction L with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.succ_mul]; omega
  constructor
  · simp only [listSum, List.length_flatMap, List.length_map, hlenB]
    rw [hconst, hlenA]
  · simp only [listDiff, List.length_flatMap, List.length_map, hlenB]
    rw [hconst, hlenA]

/-- Helper: injective map preserves `List.Nodup`. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨x, hx, hfx⟩
    have : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
    exact hnd.1 (this ▸ hx)

/-- Helper: `List.range n` is duplicate-free. -/
private theorem nodup_range_aux (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_range] at hx
    simp only [List.mem_singleton] at hy
    omega

/-- Helper: `listA r` and `listB r s` are duplicate-free. -/
theorem nodup_listA (r : Nat) : (listA r).Nodup := by
  simp only [listA, List.nodup_cons, List.mem_map, List.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    have := congrArg Prod.snd hi; omega
  · exact nodup_map_of_inj (nodup_range_aux (r - 1)) (fun i _ j _ hij => by
      have := congrArg Prod.fst hij; omega)

theorem nodup_listB (r s : Nat) (hr : 3 ≤ r) : (listB r s).Nodup := by
  simp only [listB, List.nodup_cons, List.mem_map, List.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, hk⟩
    have := congrArg Prod.fst hk
    omega
  · exact nodup_map_of_inj (nodup_range_aux (s - 1)) (fun i _ j _ hij => by
      have := congrArg Prod.snd hij; omega)

/-- **Equal covariogram (1-line swap bijection, zero Fourier!):**
For EVERY shift `u ∈ Z × Z`, the number of pairs `(p1, p2) ∈ P × P` with `p2 - p1 = u`
equals the number of pairs `(q1, q2) ∈ Q × Q` with `q2 - q1 = u`.
Specifically, the bijection `(a1, b1, a2, b2) ↦ (a1, b2, a2, b1)` maps
  `(a2 + b2) - (a1 + b1) = u`  bijectively onto  `(a2 - b1) - (a1 - b2) = u`! -/
theorem cov_pair_bijection (a1 b1 a2 b2 u : Pt) :
    subPt (addPt a2 b2) (addPt a1 b1) = u ↔ subPt (subPt a2 b1) (subPt a1 b2) = u := by
  constructor <;> intro h <;>
    (have hx := congrArg Prod.fst h
     have hy := congrArg Prod.snd h
     simp only [subPt, addPt] at hx hy ⊢
     exact Prod.ext (by omega) (by omega))

/-- Predicate form of `P = A(r) + B(r, s)` and `Q = A(r) - B(r, s)`. -/
def memP (r s : Nat) (p : Pt) : Prop :=
  ∃ a b, memA r a ∧ memB r s b ∧ addPt a b = p

def memQ (r s : Nat) (q : Pt) : Prop :=
  ∃ a b, memA r a ∧ memB r s b ∧ subPt a b = q

/-- Helper: horizontal chain `(i, y) -> (0, y)` inside `S`. -/
private theorem conn_horiz_to_zero (S : Pt → Prop) (y : Int) (n : Nat)
    (hS : ∀ k, k ≤ n → S ((k : Int), y)) :
    ConnectedIn S ((n : Int), y) (0, y) := by
  induction n with
  | zero => exact ConnectedIn.refl (0, y) (by simpa using hS 0 (Nat.le_refl 0))
  | succ n ih =>
    have hp := hS (n + 1) (Nat.le_refl _)
    have hq := hS n (by omega)
    have hadj : Adj (((n + 1 : Nat) : Int), y) ((n : Int), y) := by
      simp only [Adj]; omega
    exact ConnectedIn.step _ _ _ hp hq hadj (ih (fun k hk => hS k (by omega)))

/-- Helper: vertical chain `(0, y) -> (0, 0)` inside `S`. -/
private theorem conn_vert_to_zero (S : Pt → Prop) (n : Nat)
    (hS : ∀ k, k ≤ n → S (0, (k : Int))) :
    ConnectedIn S (0, (n : Int)) (0, 0) := by
  induction n with
  | zero => exact ConnectedIn.refl (0, 0) (by simpa using hS 0 (Nat.le_refl 0))
  | succ n ih =>
    have hp := hS (n + 1) (Nat.le_refl _)
    have hq := hS n (by omega)
    have hadj : Adj (0, ((n + 1 : Nat) : Int)) (0, (n : Int)) := by
      simp only [Adj]; omega
    exact ConnectedIn.step _ _ _ hp hq hadj (ih (fun k hk => hS k (by omega)))

/-- Helper: downward vertical chain `(0, -(n : Int)) -> (0, 0)` inside `S`. -/
private theorem conn_vert_neg_to_zero (S : Pt → Prop) (n : Nat)
    (hS : ∀ k, k ≤ n → S (0, -(k : Int))) :
    ConnectedIn S (0, -(n : Int)) (0, 0) := by
  induction n with
  | zero => exact ConnectedIn.refl (0, 0) (by simpa using hS 0 (Nat.le_refl 0))
  | succ n ih =>
    have hp := hS (n + 1) (Nat.le_refl _)
    have hq := hS n (by omega)
    have hadj : Adj (0, -((n + 1 : Nat) : Int)) (0, -(n : Int)) := by
      simp only [Adj]; omega
    exact ConnectedIn.step _ _ _ hp hq hadj (ih (fun k hk => hS k (by omega)))

/-- **Connectivity of `P = A + B`:** every cell in `P` connects to `(0, 0)` inside `P`. -/
theorem memP_connected_to_zero (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (p : Pt) (hp : memP r s p) :
    ConnectedIn (memP r s) p (0, 0) := by
  have hcol0 : ∀ m : Nat, m ≤ 2 * (s - 1) - 1 → memP r s (0, (m : Int)) := by
    intro m hm
    by_cases hme : m % 2 = 0
    · exact ⟨(0, 0), (0, (m : Int)), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]⟩
    · exact ⟨(0, 1), (0, ((m - 1 : Nat) : Int)), Or.inr ⟨rfl, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]; omega⟩
  have hrow0 : ∀ i : Nat, i ≤ 2 * (r - 1) - 1 → memP r s ((i : Int), 0) := by
    intro i hi
    by_cases hsmall : i < r - 1
    · exact ⟨((i : Int), 0), (0, 0), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]⟩
    · exact ⟨(((i - (r - 1) : Nat) : Int), 0), ((r - 1 : Nat), 0),
        Or.inl ⟨by omega, by omega, rfl⟩, Or.inr ⟨rfl, rfl⟩, by simp [addPt]; omega⟩
  rcases hp with ⟨a, b, ha, hb, rfl⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩ | ⟨hb1, hb2⟩
  · rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩
    · have h1 : ConnectedIn (memP r s) (addPt a b) (0, b.2) := by
        have hstep := conn_horiz_to_zero (memP r s) b.2 a.1.toNat (fun k hk =>
          ⟨((k : Int), 0), b, Or.inl ⟨by omega, by omega, rfl⟩,
            Or.inl ⟨hb1, hb2, hb3, hb4⟩, by simp [addPt, hb1]⟩)
        simpa [addPt, hb1, ha3, show (a.1.toNat : Int) = a.1 by omega] using hstep
      have h2 := conn_vert_to_zero (memP r s) b.2.toNat (fun k hk =>
        hcol0 k (by omega))
      exact ConnectedIn.trans h1 (by simpa [show (b.2.toNat : Int) = b.2 by omega] using h2)
    · have h2 := conn_vert_to_zero (memP r s) (b.2 + 1).toNat (fun k hk =>
        hcol0 k (by omega))
      have heq : addPt a b = (0, ((b.2 + 1).toNat : Int)) := by
        simp [addPt, ha1, ha2, hb1]; omega
      rwa [heq]
  · rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩
    · have h1 := conn_horiz_to_zero (memP r s) 0 (a.1.toNat + (r - 1)) (fun k hk =>
        hrow0 k (by omega))
      have heq : addPt a b = (((a.1.toNat + (r - 1) : Nat) : Int), 0) := by
        simp [addPt, hb1, hb2, ha3]; omega
      rwa [heq]
    · have hdown : memP r s ((r - 1 : Nat), 0) := hrow0 (r - 1) (by omega)
      have hup : memP r s (addPt a b) := ⟨a, b, Or.inr ⟨ha1, ha2⟩, Or.inr ⟨hb1, hb2⟩, rfl⟩
      have hadj : Adj (addPt a b) ((r - 1 : Nat), 0) := by
        simp [Adj, addPt, ha1, ha2, hb1, hb2]
      exact ConnectedIn.step _ _ _ hup hdown hadj
        (conn_horiz_to_zero (memP r s) 0 (r - 1) (fun k hk => hrow0 k (by omega)))

/-- **Connectivity of `Q = A - B`:** every cell in `Q` connects to `(0, 0)` inside `Q`. -/
theorem memQ_connected_to_zero (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s)
    (q : Pt) (hq : memQ r s q) :
    ConnectedIn (memQ r s) q (0, 0) := by
  have hcol0 : ∀ m : Nat, m ≤ 2 * (s - 2) → memQ r s (0, -(m : Int)) := by
    intro m hm
    by_cases hme : m % 2 = 0
    · exact ⟨(0, 0), (0, (m : Int)), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [subPt]⟩
    · exact ⟨(0, 1), (0, ((m + 1 : Nat) : Int)), Or.inr ⟨rfl, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [subPt]; omega⟩
  have hneg_row0' : ∀ m : Nat, m ≤ r - 1 → memQ r s (-(m : Int), 0) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨(0, 0), (0, 0), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [subPt]⟩
    · exact ⟨(((r - 1 - m : Nat) : Int), 0), ((r - 1 : Nat), 0),
        Or.inl ⟨by omega, by omega, rfl⟩, Or.inr ⟨rfl, rfl⟩, by simp [subPt]; omega⟩
  have hneg_horiz : ∀ m : Nat, m ≤ r - 1 → ConnectedIn (memQ r s) (-(m : Int), 0) (0, 0) := by
    intro m hm
    induction m with
    | zero => exact ConnectedIn.refl (0, 0) (by simpa using hneg_row0' 0 (by omega))
    | succ m ih =>
      have hp := hneg_row0' (m + 1) hm
      have hq' := hneg_row0' m (by omega)
      have hadj : Adj (-((m + 1 : Nat) : Int), 0) (-(m : Int), 0) := by
        simp only [Adj]; omega
      exact ConnectedIn.step _ _ _ hp hq' hadj (ih (by omega))
  rcases hq with ⟨a, b, ha, hb, rfl⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩ | ⟨hb1, hb2⟩
  · rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩
    · have h1 : ConnectedIn (memQ r s) (subPt a b) (0, -b.2) := by
        have hstep := conn_horiz_to_zero (memQ r s) (-b.2) a.1.toNat (fun k hk =>
          ⟨((k : Int), 0), b, Or.inl ⟨by omega, by omega, rfl⟩,
            Or.inl ⟨hb1, hb2, hb3, hb4⟩, by simp [subPt, hb1]⟩)
        simpa [subPt, hb1, ha3, show (a.1.toNat : Int) = a.1 by omega] using hstep
      have h2 := conn_vert_neg_to_zero (memQ r s) b.2.toNat (fun k hk =>
        hcol0 k (by omega))
      exact ConnectedIn.trans h1 (by simpa [show (b.2.toNat : Int) = b.2 by omega] using h2)
    · by_cases hb0 : b.2 = 0
      · have h0 := hcol0 0 (by omega)
        have hup : memQ r s (subPt a b) := ⟨a, b, Or.inr ⟨ha1, ha2⟩, Or.inl ⟨hb1, hb2, hb3, hb4⟩, rfl⟩
        have hadj : Adj (subPt a b) (0, 0) := by simp [Adj, subPt, ha1, ha2, hb1, hb0]
        exact ConnectedIn.step _ _ _ hup h0 hadj (ConnectedIn.refl (0, 0) h0)
      · have h2 := conn_vert_neg_to_zero (memQ r s) (b.2 - 1).toNat (fun k hk =>
          hcol0 k (by omega))
        have heq : subPt a b = (0, -(((b.2 - 1).toNat : Int))) := by
          simp [subPt, ha1, ha2, hb1]; omega
        rwa [heq]
  · rcases ha with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩
    · have h1 := hneg_horiz ((r - 1 : Nat) - a.1.toNat) (by omega)
      have heq : subPt a b = (-((((r - 1 : Nat) - a.1.toNat : Nat) : Int)), 0) := by
        simp [subPt, hb1, hb2, ha3]; omega
      rwa [heq]
    · have hdown := hneg_row0' (r - 1) (Nat.le_refl _)
      have hup : memQ r s (subPt a b) := ⟨a, b, Or.inr ⟨ha1, ha2⟩, Or.inr ⟨hb1, hb2⟩, rfl⟩
      have hadj : Adj (subPt a b) (-((r - 1 : Nat) : Int), 0) := by
        simp [Adj, subPt, ha1, ha2, hb1, hb2]
      exact ConnectedIn.step _ _ _ hup hdown hadj (hneg_horiz (r - 1) (Nat.le_refl _))

/-- **Exact topmost-row invariant distinguishing `Q` from both `P` and `rotate180 P`:**
- `P` has `max y = 2*(s - 2) + 1`, with **exactly 1** cell `(0, 2*(s-2)+1)` on it;
- `rotate180 P` has `max y = 0`, with at least `4` cells `{(0,0), (-1,0), (-2,0), (-3,0)}` (in fact `2*r - 2 >= 4`) on it;
- `Q` has `max y = 1`, with **exactly 2** cells `{(0, 1), (-(r-1), 1)}` on it.
Therefore `Q` is neither a translate of `P` nor a translate of `rotate180 P`! -/
theorem top_row_distinguishes (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    -- (1) P: every cell has y <= 2*(s-2)+1, and UNIQUE cell has y = 2*(s-2)+1
    (∀ p, memP r s p → p.2 ≤ 2 * (s - 2 : Int) + 1) ∧
    (∀ p, memP r s p → p.2 = 2 * (s - 2 : Int) + 1 → p = (0, 2 * (s - 2 : Int) + 1)) ∧
    memP r s (0, 2 * (s - 2 : Int) + 1) ∧
    -- (2) rotate180 P: every cell has y <= 0, and at least 3 distinct cells have y = 0
    (∀ p, memP r s p → (negPt p).2 ≤ 0) ∧
    (memP r s (0, 0) ∧ memP r s (1, 0) ∧ memP r s (2, 0)) ∧
    -- (3) Q: every cell has y <= 1, and EXACTLY 2 distinct cells have y = 1
    (∀ q, memQ r s q → q.2 ≤ 1) ∧
    (∀ q, memQ r s q → q.2 = 1 → q = (0, 1) ∨ q = (-(r - 1 : Int), 1)) ∧
    memQ r s (0, 1) ∧ memQ r s (-(r - 1 : Int), 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
      (simp only [addPt]; omega)
  · rintro _ ⟨a, b, ha, hb, rfl⟩ hy
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
      (simp only [addPt] at hy ⊢; exact Prod.ext (by omega) (by omega))
  · exact ⟨(0, 1), (0, 2 * (s - 2 : Int)), Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]; omega⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
      (simp only [negPt, addPt]; omega)
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨(0, 0), (0, 0), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]⟩
    · exact ⟨(1, 0), (0, 0), Or.inl ⟨by omega, by omega, rfl⟩,
        Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]⟩
    · by_cases hr3 : r = 3
      · exact ⟨(0, 0), ((r - 1 : Nat), 0), Or.inl ⟨by omega, by omega, rfl⟩,
          Or.inr ⟨rfl, rfl⟩, by simp [addPt]; omega⟩
      · exact ⟨(2, 0), (0, 0), Or.inl ⟨by omega, by omega, rfl⟩,
          Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _, _⟩ | ⟨_, _⟩ <;>
      (simp only [subPt]; omega)
  · rintro _ ⟨a, b, ha, hb, rfl⟩ hy
    rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _, _⟩ | ⟨_, _⟩
    · simp only [subPt] at hy; omega
    · simp only [subPt] at hy; omega
    · left; simp only [subPt] at hy ⊢; exact Prod.ext (by omega) (by omega)
    · right; simp only [subPt] at hy ⊢; exact Prod.ext (by omega) (by omega)
  · exact ⟨(0, 1), (0, 0), Or.inr ⟨rfl, rfl⟩,
      Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [subPt]⟩
  · exact ⟨(0, 1), ((r - 1 : Nat), 0), Or.inr ⟨rfl, rfl⟩,
      Or.inr ⟨rfl, rfl⟩, by simp [subPt]; omega⟩

/-- **Corollary (`Q` is neither a translate of `P` nor a translate of `rotate180 P`):** -/
theorem not_translate_P_or_rot180 (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (¬ ∃ v : Pt, ∀ q, memQ r s q ↔ memP r s (subPt q v)) ∧
    (¬ ∃ v : Pt, ∀ q, memQ r s q ↔ memP r s (negPt (subPt q v))) := by
  obtain ⟨hPmax, hPuniq, _, hMPmax, ⟨hP0, hP1, hP2⟩, hQmax, _, hQ0, hQ1⟩ :=
    top_row_distinguishes r s hr hs
  constructor
  · rintro ⟨v, hv⟩
    -- Translate of Q's topmost row `y = 1` must be P's topmost row `y = 2*(s-2)+1`!
    have h1 := (hv (0, 1)).mp hQ0
    have h2 := (hv (-(r - 1 : Int), 1)).mp hQ1
    have hvy_le : 1 - v.2 ≤ 2 * (s - 2 : Int) + 1 := by
      have := hPmax _ h1; simp only [subPt] at this; omega
    have hvy_ge : 2 * (s - 2 : Int) + 1 ≤ 1 - v.2 := by
      have htop : memP r s (0, 2 * (s - 2 : Int) + 1) :=
        ⟨(0, 1), (0, 2 * (s - 2 : Int)), Or.inr ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, by omega, by omega, by omega⟩, by simp [addPt]; omega⟩
      have hQtop := (hv (addPt (0, 2 * (s - 2 : Int) + 1) v)).mpr (by
        have heq : subPt (addPt (0, 2 * (s - 2 : Int) + 1) v) v = (0, 2 * (s - 2 : Int) + 1) := by
          simp [subPt, addPt]
        rwa [heq])
      have := hQmax _ hQtop; simp only [addPt] at this; omega
    have heq1 := hPuniq _ h1 (by simp only [subPt]; omega)
    have heq2 := hPuniq _ h2 (by simp only [subPt]; omega)
    have hx : (0 : Int) - v.1 = (-(r - 1 : Int)) - v.1 := by
      have := congrArg Prod.fst (heq1.trans heq2.symm)
      simpa [subPt] using this
    omega
  · rintro ⟨v, hv⟩
    -- Translate of Q's topmost row `y = 1` must map into `y = 0` of P, giving 3 distinct cells in Q with `y = 1`!
    have hm0 := (hv (addPt (0, 0) v)).mpr (by
      have : negPt (subPt (addPt (0, 0) v) v) = (0, 0) := by simp [negPt, subPt, addPt]
      rwa [this])
    have hm1 := (hv (addPt (-1, 0) v)).mpr (by
      have : negPt (subPt (addPt (-1, 0) v) v) = (1, 0) := by simp [negPt, subPt, addPt]
      rwa [this])
    have hm2 := (hv (addPt (-2, 0) v)).mpr (by
      have : negPt (subPt (addPt (-2, 0) v) v) = (2, 0) := by simp [negPt, subPt, addPt]
      rwa [this])
    -- Wait: `(2, 0)` is only in `P` when `r - 1 >= 2`; our witness `hP2` proved `memP r s (2, 0)` for `r = 3` too (`(0,0)+(2,0)`).
    have hvy_le : v.2 ≤ 1 := by
      have := hQmax _ hm0; simp only [addPt] at this; omega
    have hvy_ge : 1 ≤ v.2 := by
      have h1 := (hv (0, 1)).mp hQ0
      have := hMPmax _ h1; simp only [negPt, subPt] at this; omega
    have hvy : v.2 = 1 := by omega
    -- All 3 distinct points `v`, `(-1, 0) + v`, `(-2, 0) + v` have `y = 1` and belong to `Q`,
    -- contradicting that `Q` has only 2 cells with `y = 1`!
    have hq_uniq := (top_row_distinguishes r s hr hs).2.2.2.2.2.2.1
    have c0 := hq_uniq _ hm0 (by simp [addPt, hvy])
    have c1 := hq_uniq _ hm1 (by simp [addPt, hvy])
    have c2 := hq_uniq _ hm2 (by simp [addPt, hvy])
    rcases c0 with e0 | e0 <;> rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2 <;>
      (have := congrArg Prod.fst e0; have := congrArg Prod.fst e1; have := congrArg Prod.fst e2;
       simp only [addPt] at *; omega)

/-- Exact membership of `listSum` and `listDiff`. -/
theorem mem_listSum_iff (r s : Nat) (p : Pt) :
    p ∈ listSum (listA r) (listB r s) ↔ memP r s p := by
  simp only [listSum, List.mem_flatMap, List.mem_map, memP, mem_listA_iff, mem_listB_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem mem_listDiff_iff (r s : Nat) (q : Pt) :
    q ∈ listDiff (listA r) (listB r s) ↔ memQ r s q := by
  simp only [listDiff, List.mem_flatMap, List.mem_map, memQ, mem_listA_iff, mem_listB_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

/-- Helper: `flatMap` of duplicate-free disjoint lists is duplicate-free. -/
private theorem nodup_flatMap_of_inj {α β γ : Type} {f : α → β → γ}
    {A : List α} {B : List β}
    (hndA : A.Nodup) (hndB : B.Nodup)
    (hinj : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b1 ∈ B, ∀ b2 ∈ B,
      f a1 b1 = f a2 b2 → a1 = a2 ∧ b1 = b2) :
    (A.flatMap (fun a => B.map (fun b => f a b))).Nodup := by
  induction A with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at hndA
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj hndB (fun b1 hb1 b2 hb2 h =>
        (hinj a (List.mem_cons_self ..) a (List.mem_cons_self ..) b1 hb1 b2 hb2 h).2)
    · exact ih hndA.2 (fun a1 ha1 a2 ha2 b1 hb1 b2 hb2 h =>
        hinj a1 (List.mem_cons_of_mem a ha1) a2 (List.mem_cons_of_mem a ha2) b1 hb1 b2 hb2 h)
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx
      simp only [List.mem_flatMap, List.mem_map] at hy
      rcases hx with ⟨b1, hb1, rfl⟩
      rcases hy with ⟨a2, ha2, b2, hb2, rfl⟩
      have heq := (hinj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2)
        b1 hb1 b2 hb2 hxy).1
      exact hndA.1 (heq ▸ ha2)

/-- `P = listSum (listA r) (listB r s)` and `Q = listDiff (listA r) (listB r s)` are duplicate-free. -/
theorem nodup_P_and_Q (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (listSum (listA r) (listB r s)).Nodup ∧
    (listDiff (listA r) (listB r s)).Nodup := by
  constructor
  · exact nodup_flatMap_of_inj (nodup_listA r) (nodup_listB r s hr)
      (fun a1 ha1 a2 ha2 b1 hb1 b2 hb2 h =>
        addPt_inj r s hr hs
          ((mem_listA_iff r a1).mp ha1) ((mem_listA_iff r a2).mp ha2)
          ((mem_listB_iff r s b1).mp hb1) ((mem_listB_iff r s b2).mp hb2) h)
  · exact nodup_flatMap_of_inj (nodup_listA r) (nodup_listB r s hr)
      (fun a1 ha1 a2 ha2 b1 hb1 b2 hb2 h =>
        subPt_inj r s hr hs
          ((mem_listA_iff r a1).mp ha1) ((mem_listA_iff r a2).mp ha2)
          ((mem_listB_iff r s b1).mp hb1) ((mem_listB_iff r s b2).mp hb2) h)

/-- Exact covariogram of a finite point list at shift `u ∈ Z × Z`. -/
def covariogram (L : List Pt) (u : Pt) : Nat :=
  (L.flatMap (fun p1 => L.map (fun p2 => (subPt p2 p1 == u)))).count true

/-- Helper: counting `true` in a `flatMap` equals the sum of counts. -/
private theorem count_true_flatMap {α β : Type} (L : List α) (h : α → List β) [BEq β] (v : β) :
    (L.flatMap h).count v = (L.map (fun a => (h a).count v)).sum := by
  induction L with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.count_append, ih]

/-- Helper: rewrite `covariogram` of a `flatMap` product as a 4-fold sum. -/
private theorem covariogram_flatMap_eq
    (A B : List Pt) (op : Pt → Pt → Pt) (u : Pt) :
    covariogram (A.flatMap (fun a => B.map (fun b => op a b))) u =
    (A.map (fun a1 =>
      (B.map (fun b1 =>
        (A.map (fun a2 =>
          (B.map (fun b2 =>
            (subPt (op a2 b2) (op a1 b1) == u))).count true)).sum)).sum)).sum := by
  have hsum_flatMap : ∀ (L : List Pt) (h : Pt → List Nat),
      (L.flatMap h).sum = (L.map (fun x => (h x).sum)).sum := by
    intro L h; induction L with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, List.sum_append, ih]
  unfold covariogram
  rw [count_true_flatMap]
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hsum_flatMap]
  congr 1; apply List.map_congr_left; intro a1 _
  congr 1; apply List.map_congr_left; intro b1 _
  rw [count_true_flatMap]

/-- Helper: swap two finite sums. -/
private theorem sum_swap {α β : Type} (X : List α) (Y : List β) (f : α → β → Nat) :
    (X.map (fun x => (Y.map (fun y => f x y)).sum)).sum =
    (Y.map (fun y => (X.map (fun x => f x y)).sum)).sum := by
  induction X with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction Y with
    | nil => simp
    | cons y ys ih => rw [List.map_cons, List.sum_cons, ← ih]; simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    have hadd : ∀ (L : List β) (g h : β → Nat),
        (L.map g).sum + (L.map h).sum = (L.map (fun y => g y + h y)).sum := by
      intro L g h; induction L with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ← ihy]; omega
    exact hadd Y (fun y => f x y) (fun y => (xs.map (fun x' => f x' y)).sum)

/-- **Exact equality of covariograms for ALL `u ∈ Z × Z`:**
`covariogram (A(r) + B(r, s)) u = covariogram (A(r) - B(r, s)) u`. -/
theorem covariogram_eq (r s : Nat) (u : Pt) :
    covariogram (listSum (listA r) (listB r s)) u =
    covariogram (listDiff (listA r) (listB r s)) u := by
  have hcount : ∀ (L : List Pt) (p : Pt → Bool),
      (L.map p).count true = (L.map (fun x => if p x then 1 else 0)).sum := by
    intro L p; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.count_cons, List.sum_cons, ih]
      cases h : p x <;> simp <;> omega
  simp only [listSum, listDiff, covariogram_flatMap_eq, hcount]
  calc ((listA r).map (fun a1 =>
        ((listB r s).map (fun b1 =>
          ((listA r).map (fun a2 =>
            ((listB r s).map (fun b2 =>
              if (subPt (addPt a2 b2) (addPt a1 b1) == u) = true then 1 else 0)).sum)).sum)).sum)).sum
      = ((listA r).map (fun a1 =>
          ((listA r).map (fun a2 =>
            ((listB r s).map (fun b1 =>
              ((listB r s).map (fun b2 =>
                if (subPt (addPt a2 b2) (addPt a1 b1) == u) = true then 1 else 0)).sum)).sum)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a1 _
        exact sum_swap (listB r s) (listA r) _
    _ = ((listA r).map (fun a1 =>
          ((listA r).map (fun a2 =>
            ((listB r s).map (fun b2 =>
              ((listB r s).map (fun b1 =>
                if (subPt (subPt a2 b1) (subPt a1 b2) == u) = true then 1 else 0)).sum)).sum)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a1 _
        congr 1; apply List.map_congr_left; intro a2 _
        rw [sum_swap (listB r s) (listB r s)]
        congr 1; apply List.map_congr_left; intro b2 _
        congr 1; apply List.map_congr_left; intro b1 _
        have hiff := cov_pair_bijection a1 b1 a2 b2 u
        have hbeq : (subPt (addPt a2 b2) (addPt a1 b1) == u) =
                    (subPt (subPt a2 b1) (subPt a1 b2) == u) := by
          cases h1 : (subPt (addPt a2 b2) (addPt a1 b1) == u) <;>
          cases h2 : (subPt (subPt a2 b1) (subPt a1 b2) == u)
          · rfl
          · exfalso; have := hiff.mpr (eq_of_beq h2); simp [this] at h1
          · exfalso; have := hiff.mp (eq_of_beq h1); simp [this] at h2
          · rfl
        rw [hbeq]
    _ = ((listA r).map (fun a1 =>
          ((listB r s).map (fun b2 =>
            ((listA r).map (fun a2 =>
              ((listB r s).map (fun b1 =>
                if (subPt (subPt a2 b1) (subPt a1 b2) == u) = true then 1 else 0)).sum)).sum)).sum)).sum := by
        congr 1; apply List.map_congr_left; intro a1 _
        exact sum_swap (listA r) (listB r s) _

/-- Helper: lift `ConnectedIn` along predicate equivalence. -/
private theorem connectedIn_congr {S T : Pt → Prop} {p q : Pt}
    (h : ∀ x, S x ↔ T x) (hc : ConnectedIn S p q) : ConnectedIn T p q := by
  induction hc with
  | refl a ha => exact ConnectedIn.refl a ((h a).mp ha)
  | step a b c ha hb hab _ ih =>
    exact ConnectedIn.step a b c ((h a).mp ha) ((h b).mp hb) hab ih

/-- **Main theorem (`OEIS A402915`, full `←` direction for ALL `r, s >= 3`):**
For every factorization `n = r * s` with `r >= 3` and `s >= 3`, there exist two
duplicate-free edge-connected `n`-ominoes `P, Q` with identical covariogram at
every shift `u ∈ Z × Z` such that `Q` is neither a translate of `P` nor a
translate of `rotate180 P`. -/
theorem oeis_a402915_sufficient (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ∃ P Q : List Pt,
      P.Nodup ∧ Q.Nodup ∧
      P.length = r * s ∧ Q.length = r * s ∧
      IsPolyominoList P ∧ IsPolyominoList Q ∧
      (∀ u : Pt, covariogram P u = covariogram Q u) ∧
      (¬ ∃ v : Pt, ∀ q, q ∈ Q ↔ subPt q v ∈ P) ∧
      (¬ ∃ v : Pt, ∀ q, q ∈ Q ↔ negPt (subPt q v) ∈ P) := by
  let P := listSum (listA r) (listB r s)
  let Q := listDiff (listA r) (listB r s)
  refine ⟨P, Q, (nodup_P_and_Q r s hr hs).1, (nodup_P_and_Q r s hr hs).2,
    (length_P_and_Q r s hr hs).1, (length_P_and_Q r s hr hs).2, ?_, ?_,
    fun u => covariogram_eq r s u, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hnil
      have := (length_P_and_Q r s hr hs).1
      rw [show listSum (listA r) (listB r s) = P from rfl, hnil] at this
      simp at this; exact Nat.mul_ne_zero (by omega) (by omega) this.symm
    · intro p hp q hq
      have hP0 := memP_connected_to_zero r s hr hs p ((mem_listSum_iff r s p).mp hp)
      have hQ0 := memP_connected_to_zero r s hr hs q ((mem_listSum_iff r s q).mp hq)
      exact connectedIn_congr (fun x => (mem_listSum_iff r s x).symm)
        (ConnectedIn.trans hP0 hQ0.symm)
  · refine ⟨?_, ?_⟩
    · intro hnil
      have := (length_P_and_Q r s hr hs).2
      rw [show listDiff (listA r) (listB r s) = Q from rfl, hnil] at this
      simp at this; exact Nat.mul_ne_zero (by omega) (by omega) this.symm
    · intro p hp q hq
      have hP0 := memQ_connected_to_zero r s hr hs p ((mem_listDiff_iff r s p).mp hp)
      have hQ0 := memQ_connected_to_zero r s hr hs q ((mem_listDiff_iff r s q).mp hq)
      exact connectedIn_congr (fun x => (mem_listDiff_iff r s x).symm)
        (ConnectedIn.trans hP0 hQ0.symm)
  · rintro ⟨v, hv⟩
    exact (not_translate_P_or_rot180 r s hr hs).1 ⟨v, fun q => by
      rw [← mem_listDiff_iff r s q, ← mem_listSum_iff r s (subPt q v)]
      exact hv q⟩
  · rintro ⟨v, hv⟩
    exact (not_translate_P_or_rot180 r s hr hs).2 ⟨v, fun q => by
      rw [← mem_listDiff_iff r s q, ← mem_listSum_iff r s (negPt (subPt q v))]
      exact hv q⟩

end OEISA402915
