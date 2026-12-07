import OMAStatements.S_mo_489191
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! A recurrence at fixed group and lower weight, proved through affine lattice-point counts. -/

section


noncomputable section
namespace KostkaCone
variable {d : ℕ} {A : Type*} [AddCommGroup A]
abbrev NVec (d : ℕ) := Fin d → ℕ
abbrev ZVec (d : ℕ) := Fin d → ℤ

def liftN (n : NVec d) : ZVec d := fun i => n i

def coords (n : NVec d) : Finset (Fin d) := Finset.univ.filter (fun i => n i ≠ 0)

theorem directions (M : ZVec d →+ A) :
    ∃ H : Finset (NVec d), (∀ h ∈ H, h ≠ 0 ∧ M (liftN h) = 0) ∧
      ∀ u : NVec d, u ≠ 0 → M (liftN u) = 0 → ∃ h ∈ H, coords h = coords u := by
  classical
  let Good (s : Finset (Fin d)) := ∃ n : NVec d, n ≠ 0 ∧ M (liftN n) = 0 ∧ coords n = s
  let S := Finset.univ.filter Good
  let rep (s : Finset (Fin d)) := if h : Good s then Classical.choose h else 0
  have spec (s : Finset (Fin d)) (hs : Good s) :
      rep s ≠ 0 ∧ M (liftN (rep s)) = 0 ∧ coords (rep s) = s := by
    simpa only [rep, dif_pos hs] using Classical.choose_spec hs
  refine ⟨S.image rep, ?_, ?_⟩
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    have hgood : Good s := (Finset.mem_filter.mp hs).2
    exact ⟨(spec s hgood).1, (spec s hgood).2.1⟩
  · intro u hu huM
    have hgood : Good (coords u) := ⟨u,hu,huM,rfl⟩
    refine ⟨rep (coords u), Finset.mem_image.mpr ⟨coords u, ?_, rfl⟩, (spec _ hgood).2.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood⟩

/-- Only finitely many points in an affine fiber can avoid every available period
on the coordinates beyond a prescribed threshold. -/
theorem finite_boundary (M : ZVec d →+ A) (b : A) (T : NVec d)
    (H : Finset (NVec d))
    (hrep : ∀ u : NVec d, u ≠ 0 → M (liftN u) = 0 → ∃ h ∈ H, coords h = coords u) :
    {x : NVec d | M (liftN x) = b ∧ ¬ ∃ h ∈ H, ∀ i, h i ≠ 0 → T i ≤ x i}.Finite := by
  classical
  by_contra hi
  let f := Set.Infinite.natEmbedding _ hi
  let x (n : ℕ) : NVec d := (f n).val
  obtain ⟨j, k, hjk, hxy⟩ := wellQuasiOrdered_le (fun n => (x n, T - x n))
  have hle : x j ≤ x k := hxy.1
  have hrev : T - x j ≤ T - x k := hxy.2
  have hne : x j ≠ x k := by
    intro h
    exact hjk.ne (f.injective (Subtype.ext h))
  let u := x k - x j
  have hu : u ≠ 0 := by
    intro h
    apply hne
    funext i
    have hi := congrFun h i
    have hj : x j i ≤ x k i := hle i
    change x k i - x j i = 0 at hi
    omega
  have heq : liftN u = liftN (x k) - liftN (x j) := by
    funext i
    exact Nat.cast_sub (hle i)
  have huM : M (liftN u) = 0 := by
    rw [heq, map_sub, (f k).property.1, (f j).property.1, sub_self]
  obtain ⟨h, hh, hsupp⟩ := hrep u hu huM
  apply (f k).property.2
  refine ⟨h, hh, ?_⟩
  intro i hi
  have hmem : i ∈ coords h := by simpa [coords] using hi
  rw [hsupp] at hmem
  have hpos : x k i - x j i ≠ 0 := by simpa [coords, u] using hmem
  have hc := hrev i
  change T i - x j i ≤ T i - x k i at hc
  change T i ≤ x k i
  omega


/-- The ordinary finite-difference operator in a nonnegative lattice direction. -/
def delta (h : NVec d) (f : ZVec d → ℤ) (x : ZVec d) : ℤ :=
  f x - f (x - liftN h)

def diffs : List (NVec d) → (ZVec d → ℤ) → ZVec d → ℤ
  | [], f => f
  | h :: L, f => delta h (diffs L f)

theorem delta_comm (g h : NVec d) (f : ZVec d → ℤ) :
    delta g (delta h f) = delta h (delta g f) := by
  funext x
  simp only [delta]
  rw [sub_right_comm x (liftN g) (liftN h)]
  abel

theorem delta_diffs (h : NVec d) (L : List (NVec d)) (f : ZVec d → ℤ) :
    delta h (diffs L f) = diffs L (delta h f) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [diffs, diffs, delta_comm, ih]

/-- Vanishing in the backwards coordinate box of a difference operator implies
vanishing of its output at the upper corner. -/
theorem diffs_local (L : List (NVec d)) (f : ZVec d → ℤ) (x : ZVec d)
    (hzero : ∀ s : NVec d, s ≤ L.sum → f (x - liftN s) = 0) :
    diffs L f x = 0 := by
  induction L generalizing x with
  | nil =>
    have hz : liftN (0 : NVec d) = 0 := by ext i; simp [liftN]
    simpa [diffs, hz] using hzero 0 (by simp)
  | cons a L ih =>
    have hv : ∀ s : NVec d, s ≤ L.sum → f (x - liftN s) = 0 := by
      intro s hs
      exact hzero s (le_trans hs (by simp))
    have hw : ∀ s : NVec d, s ≤ L.sum → f (x - liftN a - liftN s) = 0 := by
      intro s hs
      have hu := hzero (a + s) (by simpa using add_le_add_left hs a)
      convert hu using 2
      ext i
      simp [liftN]
      abel
    simp [diffs,delta,ih x hv,ih (x - liftN a) hw]

def fiber (M : ZVec d →+ A) (b : A) (x : ZVec d) : ℤ := by
  classical
  exact if 0 ≤ x ∧ M x = b then 1 else 0

theorem fiber_delta_zero (M : ZVec d →+ A) (b : A) (h : NVec d) (x : ZVec d)
    (hh : M (liftN h) = 0) (hx : ∀ i, h i ≠ 0 → (h i : ℤ) ≤ x i) :
    delta h (fiber M b) x = 0 := by
  classical
  have hiff : 0 ≤ x - liftN h ↔ 0 ≤ x := by
    constructor
    · intro hn i
      have ht := hn i
      change 0 ≤ x i - (h i : ℤ) at ht
      change 0 ≤ x i
      omega
    · intro hn i
      change 0 ≤ x i - (h i : ℤ)
      by_cases hh : h i = 0
      · simpa [hh] using hn i
      · exact sub_nonneg.mpr (hx i hh)
  simp [delta, fiber, hiff,map_sub, hh]

theorem vanishes_past_period (M : ZVec d →+ A) (b : A) (h : NVec d)
    (hh : M (liftN h) = 0) (L : List (NVec d)) (hm : h ∈ L) (x : ZVec d)
    (hx : ∀ i, h i ≠ 0 → (L.sum i : ℤ) ≤ x i) : diffs L (fiber M b) x = 0 := by
  induction L generalizing x with
  | nil => simp at hm
  | cons a L ih =>
    rcases List.mem_cons.mp hm with hEq | ht
    · subst a
      rw [diffs, delta_diffs]
      apply diffs_local
      intro s hs
      apply fiber_delta_zero _ _ _ _ hh
      intro i hi
      have hv := hx i hi
      have hw : s i ≤ L.sum i := hs i
      simp only [List.sum_cons,Pi.add_apply,Nat.cast_add] at hv
      change (h i : ℤ) ≤ x i - (s i : ℤ)
      omega
    · have hleft : ∀ i, h i ≠ 0 → ((L.sum i : ℕ) : ℤ) ≤ x i := by
        intro i hi
        have hv := hx i hi
        simp only [List.sum_cons,Pi.add_apply,Nat.cast_add] at hv
        omega
      have hright : ∀ i, h i ≠ 0 → ((L.sum i : ℕ) : ℤ) ≤ (x - liftN a) i := by
        intro i hi
        have hv := hx i hi
        simp only [List.sum_cons,Pi.add_apply,Nat.cast_add] at hv
        change ((L.sum i : ℕ) : ℤ) ≤ x i - (a i : ℤ)
        omega
      simp [diffs,delta,ih ht x hleft,ih ht (x-liftN a) hright]

theorem diffs_off_fiber (M : ZVec d →+ A) (b : A) (L : List (NVec d))
    (hh : ∀ h ∈ L, M (liftN h) = 0) (x : ZVec d) (hx : M x ≠ b) :
    diffs L (fiber M b) x = 0 := by
  classical
  induction L generalizing x with
  | nil => simp [diffs, fiber, hx]
  | cons a L ih =>
    have hL : ∀ h ∈ L, M (liftN h) = 0 := fun h hm => hh h (List.mem_cons_of_mem a hm)
    have ha := hh a (List.mem_cons_self ..)
    have hx' : M (x - liftN a) ≠ b := by simpa [ha] using hx
    simp [diffs, delta, ih hL x hx, ih hL _ hx']

/-- A single, explicitly finite family of nonzero periods depending on the
matrix alone turns *every* affine fiber indicator into a finite numerator. -/
theorem finite_difference_numerator (M : ZVec d →+ A) :
    ∃ L : List (NVec d), (∀ h ∈ L, h ≠ 0 ∧ M (liftN h) = 0) ∧
      ∀ b : A, {n : NVec d | diffs L (fiber M b) (liftN n) ≠ 0}.Finite := by
  classical
  obtain ⟨H, hH, hrep⟩ := directions M
  refine ⟨H.toList, by simpa using hH, ?_⟩
  intro b
  apply (finite_boundary M b H.toList.sum H hrep).subset
  intro x hx
  constructor
  · by_contra h
    exact hx (diffs_off_fiber _ _ _ (fun h hh => (hH h (by simpa using hh)).2) _ h)
  · rintro ⟨h, hh, ht⟩
    apply hx
    apply vanishes_past_period M b h (hH _ hh).2 H.toList (by simpa using hh)
    intro i hi
    change ((H.toList.sum i : ℕ) : ℤ) ≤ (x i : ℤ)
    exact_mod_cast ht i hi

theorem diffs_off_orthant (M : ZVec d →+ A) (b : A) (L : List (NVec d))
    (x : ZVec d) (hx : ¬ 0 ≤ x) : diffs L (fiber M b) x = 0 := by
  classical
  apply diffs_local
  intro s _
  have hx' : ¬ 0 ≤ x - liftN s := by
    intro hn
    apply hx
    intro i
    have hi := hn i
    change 0 ≤ x i - (s i : ℤ) at hi
    change 0 ≤ x i
    omega
  simp [fiber, hx']

/-- Rationality as a polynomial numerator in the full integer lattice. -/
theorem finite_numerator (M : ZVec d →+ A) :
    ∃ L : List (NVec d), (∀ h ∈ L, h ≠ 0 ∧ M (liftN h) = 0) ∧
      ∀ b : A, (Function.support (diffs L (fiber M b))).Finite := by
  obtain ⟨L,hL,hfin⟩ := finite_difference_numerator M
  refine ⟨L,hL, fun b => ((hfin b).image liftN).subset ?_⟩
  intro x hx
  have hpos : 0 ≤ x := by
    by_contra h
    exact hx (diffs_off_orthant M b L x h)
  let n : NVec d := fun i => (x i).toNat
  have hn : liftN n = x := by
    funext i
    exact Int.toNat_of_nonneg (hpos i)
  refine ⟨n, ?_, hn⟩
  change diffs L (fiber M b) (liftN n) ≠ 0
  rw [hn]
  exact hx

end KostkaCone

end

end

section


/-!
Pushforward of lattice functions under an additive degree map. On each fiber
only finitely many nonzero terms are allowed. Translation commutes with the
pushforward, as do arbitrary finite products of difference operators.
-/
noncomputable section
open scoped BigOperators
open Classical Function
namespace KostkaPush
variable {D E R : Type*} [AddCommGroup D] [AddCommGroup E] [AddCommGroup R]

def piece (π : D →+ E) (f : D → R) (y : E) (x : D) : R :=
  if π x = y then f x else 0

def locallyFinite (π : D →+ E) (f : D → R) := ∀ y, HasFiniteSupport (piece π f y)

def push (π : D →+ E) (f : D → R) (y : E) : R := ∑ᶠ x, piece π f y x

def shift (a : D) (f : D → R) (x : D) : R := f (x-a)

def difference (a : D) (f : D → R) : D → R := f - shift a f

def differences : List D → (D → R) → D → R
  | [], f => f
  | h :: L, f => difference h (differences L f)

private theorem piece_shift (π : D →+ E) (a : D) (f : D → R) (y : E) :
    piece π (shift a f) y = (piece π f (y - π a)) ∘ (fun x => x - a) := by
  funext x
  simp [piece, shift, sub_left_inj]

theorem push_shift (π : D →+ E) (a : D) (f : D → R) :
    push π (shift a f) = shift (π a) (push π f) := by
  funext y
  change (∑ᶠ x, piece π (shift a f) y x) = ∑ᶠ x, piece π f (y - π a) x
  rw [piece_shift]
  exact finsum_comp (g := piece π f (y - π a)) (fun x : D => x - a)
    ⟨fun _ _ hh => sub_left_inj.mp hh, fun x => ⟨x + a, add_sub_cancel_right x a⟩⟩

theorem locallyFinite_shift (π : D →+ E) (a : D) {f : D → R} (h : locallyFinite π f) :
    locallyFinite π (shift a f) := by
  intro y
  rw [piece_shift]
  exact HasFiniteSupport.comp_of_injective (fun _ _ hxy => sub_left_inj.mp hxy) (h _)

private theorem piece_sub (π : D →+ E) (f g : D → R) (y : E) :
    piece π (f - g) y = piece π f y - piece π g y := by
  funext x
  simp only [piece, Pi.sub_apply]
  split_ifs <;> simp

theorem push_sub (π : D →+ E) (f g : D → R) (hf : locallyFinite π f) (hg : locallyFinite π g) :
    push π (f-g) = push π f - push π g := by
  funext y
  simp only [push, piece_sub, Pi.sub_apply]
  exact finsum_sub_distrib (hf y) (hg y)

theorem locallyFinite_diff (π : D →+ E) (a : D) {f : D → R} (h : locallyFinite π f) :
    locallyFinite π (difference a f) := by
  intro y
  rw [difference, piece_sub]
  exact (h y).sub ((locallyFinite_shift π a h) y)

theorem locallyFinite_diffs (π : D →+ E) (L : List D) {f : D → R} (h : locallyFinite π f) :
    locallyFinite π (differences L f) := by
  induction L with
  | nil => exact h
  | cons a L ih => exact locallyFinite_diff π a ih

theorem push_diffs (π : D →+ E) (L : List D) (f : D → R) (hf : locallyFinite π f) :
    push π (differences L f) = differences (L.map π) (push π f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [differences, List.map_cons, difference]
    rw [push_sub π _ _ (locallyFinite_diffs π L hf)
      (locallyFinite_shift π a (locallyFinite_diffs π L hf)), push_shift, ih]

theorem finite_push (π : D →+ E) (f : D → R) (hf : HasFiniteSupport f) :
    HasFiniteSupport (push π f) := by
  apply (hf.image π).subset
  intro y hy
  by_contra h
  apply hy
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  by_cases hxy : π x = y
  · have hx : f x = 0 := by
      by_contra hnon
      exact h ⟨x,hnon,hxy⟩
    simp [piece,hx]
  · simp [piece,hxy]

/-- If an additive height of a projected nonnegative integer vector bounds
its total coordinate sum, every fiber in the positive orthant is finite. -/
theorem finite_fibers_of_height {d : ℕ} (π : (Fin d → ℤ) →+ E) (w : E → ℤ)
    (hw : ∀ x : Fin d → ℤ, 0 ≤ x → ∑ i, x i ≤ w (π x))
    (f : (Fin d → ℤ) → R) (hf : ∀ x, f x ≠ 0 → 0 ≤ x) : locallyFinite π f := by
  intro y
  apply (Set.finite_Icc (0 : Fin d → ℤ) (fun _ => w y)).subset
  intro x hx
  have hn : piece π f y x ≠ 0 := hx
  have heq : π x = y := by by_contra hh; simp [piece,hh] at hn
  have hn' : f x ≠ 0 := by simpa [piece,heq] using hn
  have h0 := hf x hn'
  refine ⟨h0,fun i => ?_⟩
  calc
    x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    _ ≤ w y := heq ▸ hw x h0

/-- Fiberwise coordinate bounds are sufficient even when whole fibers of π are infinite. -/
theorem finite_fibers_of_box {d : ℕ} (π : (Fin d → ℤ) →+ E) (f : (Fin d → ℤ) → R)
    (upper : E → Fin d → ℤ)
    (bounded : ∀ x, f x ≠ 0 → 0 ≤ x ∧ x ≤ upper (π x)) : locallyFinite π f := by
  intro y
  apply (Set.finite_Icc (0 : Fin d → ℤ) (upper y)).subset
  intro x hx
  have hn : piece π f y x ≠ 0 := hx
  have heq : π x = y := by by_contra hh; simp [piece,hh] at hn
  have hn' : f x ≠ 0 := by simpa [piece,heq] using hn
  simpa [heq] using bounded x hn'

end KostkaPush
end

end

section


/-! Finite differences give a finite numerator after projecting a lattice-point count. -/
noncomputable section
namespace KostkaProjection
open Function
open KostkaCone (NVec ZVec liftN fiber)
variable {d : ℕ} {A E : Type*} [AddCommGroup A] [AddCommGroup E]

/-- Both implementations use the ordinary backward difference on the ambient group. -/
theorem lift_differences (L : List (NVec d)) (f : ZVec d → ℤ) :
    KostkaCone.diffs L f = KostkaPush.differences (L.map liftN) f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    funext x
    simp only [KostkaCone.diffs, KostkaCone.delta, List.map_cons,
      KostkaPush.differences, KostkaPush.difference, Pi.sub_apply, KostkaPush.shift, ih]

/-- For every right-hand side b, project the nonnegative solutions of M x = b.
A single finite list of homogeneous directions, independent of b, gives a finite
numerator for all projected fibers with finite coefficient multiplicities. -/
theorem projected_fiber (M : ZVec d →+ A) (π : ZVec d →+ E) :
    ∃ L : List (NVec d), (∀ h ∈ L, h ≠ 0 ∧ M (liftN h) = 0) ∧
    ∀ b, KostkaPush.locallyFinite π (fiber M b) →
      HasFiniteSupport (KostkaPush.differences (L.map (fun h => π (liftN h)))
        (KostkaPush.push π (fiber M b))) := by
  obtain ⟨L, hL, hfin⟩ := KostkaCone.finite_numerator M
  refine ⟨L,hL,fun b hf => ?_⟩
  have h := KostkaPush.finite_push π _ (hfin b)
  rw [lift_differences, KostkaPush.push_diffs π _ _ hf] at h
  simpa only [List.map_map, Function.comp_def] using h

end KostkaProjection
end

end

section


/-! The finite-dimensional cone theorem with three named blocks of coordinates. -/
noncomputable section
open Classical Function
namespace KostkaBlocks
variable {I J K A E : Type*} [Fintype I] [Fintype J] [Fintype K]
  [AddCommGroup A] [AddCommGroup E]
abbrev Dom (I J K : Type*) := (I → ℤ) × ((J → ℤ) × (K → ℤ))
abbrev dim (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] := Fintype.card (I ⊕ (J ⊕ K))

private noncomputable def pack (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] :
    KostkaCone.ZVec (dim I J K) ≃+ Dom I J K := by
  let e := Fintype.equivFin (I ⊕ (J ⊕ K))
  exact {
    toFun := fun x => (fun i => x (e (Sum.inl i)),
      (fun j => x (e (Sum.inr (Sum.inl j))),fun k => x (e (Sum.inr (Sum.inr k)))))
    invFun := fun x t => Sum.elim x.1 (Sum.elim x.2.1 x.2.2) (e.symm t)
    left_inv := by
      intro x; funext t
      obtain ⟨v,rfl⟩ := e.surjective t
      rcases v with i | j | k <;> simp
    right_inv := by
      rintro ⟨x,y,z⟩
      simp
    map_add' := by intros; rfl }

private theorem pack_nonneg (x : KostkaCone.ZVec (dim I J K)) :
    0 ≤ pack I J K x ↔ 0 ≤ x := by
  let e := Fintype.equivFin (I ⊕ (J ⊕ K))
  constructor
  · intro hx t
    obtain ⟨v,rfl⟩ := e.surjective t
    rcases v with i | j | k
    · exact hx.1 i
    · exact hx.2.1 j
    · exact hx.2.2 k
  · intro hx
    exact ⟨fun i => hx (e (Sum.inl i)),
      fun j => hx (e (Sum.inr (Sum.inl j))), fun k => hx (e (Sum.inr (Sum.inr k)))⟩

def fiber (M : Dom I J K →+ A) (b : A) (x : Dom I J K) : ℤ :=
  if 0 ≤ x ∧ M x = b then 1 else 0

/-- A bound on every nonnegative coordinate in each graded slice proves finite
coefficient multiplicities. The bound may depend on the observed degree. -/
theorem finite_block_box (M : Dom I J K →+ A) (π : Dom I J K →+ E) (b : A)
    (upper : E → Dom I J K) (bound : ∀ x, 0 ≤ x → M x = b → x ≤ upper (π x)) :
    KostkaPush.locallyFinite π (fiber M b) := by
  intro y
  apply (Set.finite_Icc (0 : Dom I J K) (upper y)).subset
  intro x hx
  have hn : KostkaPush.piece π (fiber M b) y x ≠ 0 := hx
  by_cases hxy : π x = y
  · by_cases hx0 : 0 ≤ x ∧ M x = b
    · exact ⟨hx0.1,hxy ▸ bound x hx0.1 hx0.2⟩
    · simp [KostkaPush.piece,fiber,hxy,hx0] at hn
  · simp [KostkaPush.piece,hxy] at hn

/-- Every nonnegative affine lattice-point count on three finite coordinate
blocks has a finite-difference numerator for every degree map with finite
coefficient multiplicities on the fiber being counted. Directions are
nonnegative, nonzero, homogeneous for M, and independent of b. -/
theorem block_projection (M : Dom I J K →+ A) (π : Dom I J K →+ E) :
    ∃ L : List (Dom I J K), (∀ h ∈ L, h ≠ 0 ∧ 0 ≤ h ∧ M h = 0) ∧
    ∀ b, KostkaPush.locallyFinite π (fiber M b) →
      HasFiniteSupport (KostkaPush.differences (L.map π) (KostkaPush.push π (fiber M b))) := by
  let e := pack I J K
  let M' := M.comp e.toAddMonoidHom
  let π' := π.comp e.toAddMonoidHom
  obtain ⟨L,hL,hfin⟩ := KostkaProjection.projected_fiber M' π'
  let v (h : KostkaCone.NVec (dim I J K)) := e (KostkaCone.liftN h)
  refine ⟨L.map v,?_,?_⟩
  · intro h hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    have hs := hL a ha
    refine ⟨?_,?_,hs.2⟩
    · intro hz
      have hu : KostkaCone.liftN a = 0 := e.injective (by simpa only [map_zero] using hz)
      apply hs.1
      funext i
      have hi := congrFun hu i
      change (a i : ℤ) = 0 at hi
      exact_mod_cast hi
    · apply (pack_nonneg _).mpr
      intro i
      exact Int.natCast_nonneg _
  · intro b hb
    have hf : KostkaCone.fiber M' b = fiber M b ∘ e := by
      funext x
      simp only [fiber, KostkaCone.fiber, comp_apply, e, pack_nonneg]
      rfl
    have hlocal : KostkaPush.locallyFinite π' (KostkaCone.fiber M' b) := by
      rw [hf]
      intro y
      exact HasFiniteSupport.comp_of_injective e.injective (hb y)
    have heq : KostkaPush.push π' (KostkaCone.fiber M' b) = KostkaPush.push π (fiber M b) := by
      rw [hf]
      funext y
      exact finsum_comp (g := KostkaPush.piece π (fiber M b) y) e e.bijective
    have hh := hfin b hlocal
    rw [heq] at hh
    have hm : (L.map v).map π = L.map (fun h => π' (KostkaCone.liftN h)) := by
      rw [List.map_map]
      rfl
    rw [hm]
    exact hh

end KostkaBlocks
end

end

section


/-!
Common denominators for finitely many signed Weyl terms, followed by exact
regrouping of q-degrees into polynomial coefficients on the weight lattice.
-/
noncomputable section
open Function Polynomial KostkaPush
open scoped Polynomial
namespace KostkaWeyl
variable {E : Type*} [AddCommGroup E]

theorem difference_comm (a b : E) (f : E → ℤ) :
    difference a (difference b f) = difference b (difference a f) := by
  funext x
  simp only [difference,shift,Pi.sub_apply]
  rw [sub_right_comm x a b]
  abel

theorem commute_one (a : E) (L : List E) (f : E → ℤ) :
    difference a (differences L f) = differences L (difference a f) := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [differences, differences, difference_comm, ih]

theorem commute (L K : List E) (f : E → ℤ) :
    differences L (differences K f) = differences K (differences L f) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [differences, differences, ih, commute_one]

theorem diffs_append (L K : List E) (f : E → ℤ) :
    differences (L ++ K) f = differences L (differences K f) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [differences,ih]

theorem diffs_add (L : List E) (f g : E → ℤ) :
    differences L (f+g) = differences L f + differences L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    funext x
    simp only [differences,ih,difference,shift, Pi.sub_apply, Pi.add_apply]
    abel

theorem diffs_scale (L : List E) (c : ℤ) (f : E → ℤ) :
    differences L (fun x => c * f x) = fun x => c * differences L f x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    funext x
    simp [differences, ih, difference, shift, mul_sub]

theorem diffs_finite (L : List E) {f : E → ℤ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (differences L f) := by
  induction L with
  | nil => exact hf
  | cons a L ih =>
    apply ih.sub
    exact HasFiniteSupport.comp_of_injective (fun _ _ hxy => sub_left_inj.mp hxy) ih

def RationalWith (good : E → Prop) (f : E → ℤ) : Prop :=
  ∃ L : List E, (∀ a ∈ L, good a) ∧ HasFiniteSupport (differences L f)

theorem rational_add {good : E → Prop} {f g : E → ℤ}
    (hf : RationalWith good f) (hg : RationalWith good g) : RationalWith good (f+g) := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨K,hK,hg⟩ := hg
  refine ⟨L ++ K, ?_, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hL a) (hK a)
  · rw [diffs_add, diffs_append, diffs_append, commute L K f]
    exact (diffs_finite K hf).add (diffs_finite L hg)

theorem rational_scale {good : E → Prop} {f : E → ℤ} (c : ℤ)
    (hf : RationalWith good f) : RationalWith good (fun x => c * f x) := by
  obtain ⟨L,hL,hf⟩ := hf
  refine ⟨L,hL,?_⟩
  rw [diffs_scale]
  exact HasFiniteSupport.mul_right (fun _ => c) hf

theorem rational_sum {ι : Type*} {good : E → Prop} (S : Finset ι)
    (c : ι → ℤ) (f : ι → E → ℤ) (hf : ∀ i ∈ S, RationalWith good (f i)) :
    RationalWith good (∑ i ∈ S, (fun x => c i * f i x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨[],by simp,by simp [differences,Function.HasFiniteSupport,Function.support]⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    apply rational_add (rational_scale _ (hf _ (Finset.mem_insert_self ..)))
    exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Integer q-degrees outside the ordinary polynomial are extended by zero. -/
def unpack (F : E → ℤ[X]) (y : E × ℤ) : ℤ :=
  if 0 ≤ y.2 then (F y.1).coeff y.2.toNat else 0

def weighted (a : E × ℤ) (F : E → ℤ[X]) (x : E) : ℤ[X] :=
  F x - X ^ a.2.toNat * F (x-a.1)

def weights : List (E × ℤ) → (E → ℤ[X]) → E → ℤ[X]
  | [], F => F
  | a :: L, F => weighted a (weights L F)

theorem unpack_weighted (a : E × ℤ) (ha : 0 ≤ a.2) (F : E → ℤ[X]) :
    unpack (weighted a F) = difference a (unpack F) := by
  funext y
  rcases y with ⟨x,n⟩
  rcases a with ⟨g,k⟩
  change 0 ≤ k at ha
  simp only [unpack,weighted, difference, shift, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    coeff_sub, coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega | (congr 2; all_goals omega)

theorem unpack_weights (L : List (E × ℤ)) (hL : ∀ a ∈ L, 0 ≤ a.2) (F : E → ℤ[X]) :
    unpack (weights L F) = differences L (unpack F) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [weights, unpack_weighted a (hL _ (List.mem_cons_self ..)), differences,
      ih (fun h hh => hL _ (List.mem_cons_of_mem a hh))]

omit [AddCommGroup E] in
theorem finite_weights {F : E → ℤ[X]} (hf : HasFiniteSupport (unpack F)) : HasFiniteSupport F := by
  apply (hf.image Prod.fst).subset
  intro x hx
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (F x).coeff k ≠ 0 := by
    by_contra! hh
    apply hx
    ext k
    simpa using hh k
  refine ⟨(x,(k:ℤ)),?_,rfl⟩
  simpa [Function.mem_support,unpack] using hk

def evalTerms (T : List (E × ℤ[X])) (F : E → ℤ[X]) (x : E) : ℤ[X] :=
  (T.map fun t => t.2 * F (x-t.1)).sum

theorem expansion (good : E → Prop) (hadd : ∀ {a b}, good a → good b → good (a+b))
    (L : List (E × ℤ)) (hL : ∀ a ∈ L, good a.1) :
    ∃ T : List (E × ℤ[X]), (∀ t ∈ T, good t.1) ∧
      ∀ (F : E → ℤ[X]) x, weights L F x = F x + evalTerms T F x := by
  induction L with
  | nil => exact ⟨[], by simp, by simp [weights,evalTerms]⟩
  | cons a L ih =>
    obtain ⟨T,hT,hEval⟩ := ih (fun h hh => hL h (List.mem_cons_of_mem a hh))
    let p : ℤ[X] := -X^a.2.toNat
    let extra (t : E × ℤ[X]) : E × ℤ[X] := (a.1+t.1,p*t.2)
    have hA := hL a (List.mem_cons_self ..)
    refine ⟨T ++ (a.1,p) :: T.map extra, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hT t h
      rcases List.mem_cons.mp h with rfl | h
      · exact hA
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact hadd hA (hT _ hv)
    · intro F x
      have hExtra : evalTerms (T.map extra) F x = p * evalTerms T F (x - a.1) := by
        unfold evalTerms
        simp only [List.map_map,Function.comp_def,extra,sub_add_eq_sub_sub,mul_assoc,
          List.sum_map_mul_left]
      rw [weights, weighted, hEval, hEval]
      change _ = F x + evalTerms (T ++ (a.1, p) :: T.map extra) F x
      have hs : evalTerms (T ++ (a.1,p) :: T.map extra) F x =
          evalTerms T F x + (p*F (x-a.1) + evalTerms (T.map extra) F x) := by
        simp [evalTerms]
      rw [hs,hExtra]
      dsimp [p]
      ring

/-- A finite signed sum of projected series with good shifts yields a
highest-weight-only recurrence with coefficients in Z[q], with a finitely
supported nonhomogeneous term. All coefficient/shift pairs are fixed. -/
theorem polynomial_recurrence (good : E → Prop) (hadd : ∀ {a b}, good a → good b → good (a+b))
    (F : E → ℤ[X]) (hf : RationalWith (fun a : E × ℤ => good a.1 ∧ 0 ≤ a.2) (unpack F)) :
    ∃ T : List (E × ℤ[X]), (∀ t ∈ T, good t.1) ∧ ∃ N : E → ℤ[X],
      HasFiniteSupport N ∧ ∀ x, F x = N x - evalTerms T F x := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨T,hT,hEval⟩ := expansion good hadd L (fun a ha => (hL a ha).1)
  refine ⟨T,hT,weights L F,?_,?_⟩
  · apply finite_weights
    rwa [unpack_weights L (fun a ha => (hL a ha).2)]
  · intro x
    rw [hEval]
    abel

end KostkaWeyl
end

end

section


/-! A fixed-weight recurrence for finite signed families of nonnegative affine fibers. -/
noncomputable section
open Function Polynomial
open scoped Polynomial
namespace KostkaCombine
open KostkaCone (NVec ZVec liftN fiber)
open KostkaPush (locallyFinite push)
open KostkaWeyl (RationalWith unpack evalTerms)

theorem for_affine_fibers {r : ℕ} {W A E : Type*} [AddCommGroup A] [AddCommGroup E]
    (S : Finset W) (sign : W → ℤ) (M : W → ZVec r →+ A)
    (b : W → A) (π : W → ZVec r →+ (E × ℤ))
    (good : E → Prop) (closed : ∀ {a b}, good a → good b → good (a+b))
    (lf : ∀ w ∈ S, locallyFinite (π w) (fiber (M w) (b w)))
    (pos : ∀ w ∈ S, ∀ h : NVec r, h ≠ 0 → M w (liftN h) = 0 →
      good ((π w (liftN h)).1) ∧ 0 ≤ (π w (liftN h)).2)
    (F : E → ℤ[X])
    (weyl : unpack F = ∑ w ∈ S, (fun y => sign w * push (π w) (fiber (M w) (b w)) y)) :
    ∃ T : List (E × ℤ[X]), (∀ t ∈ T, good t.1) ∧ ∃ N : E → ℤ[X],
      HasFiniteSupport N ∧ ∀ x, F x = N x - evalTerms T F x := by
  apply KostkaWeyl.polynomial_recurrence good closed F
  rw [weyl]
  apply KostkaWeyl.rational_sum
  intro w hw
  obtain ⟨L, hL, hfin⟩ := KostkaProjection.projected_fiber (M w) (π w)
  refine ⟨L.map (fun h => π w (liftN h)), ?_, hfin (b w) (lf w hw)⟩
  intro a ha
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ha
  exact pos w hw h (hL h hh).1 (hL h hh).2

/-- A common list of shifts serves the entire parameter family. In the
application the parameter is μ, the fixed lower weight in the Weyl formula. -/
theorem uniform_families {W E U : Type*} [AddCommGroup E]
    (S : Finset W) (sign : W → ℤ) (f : W → U → E → ℤ) (good : E → Prop)
    (hf : ∀ w ∈ S, ∃ L : List E, (∀ h ∈ L, good h) ∧
      ∀ u, HasFiniteSupport (KostkaPush.differences L (f w u))) :
    ∃ L : List E, (∀ h ∈ L, good h) ∧
      ∀ u, HasFiniteSupport (KostkaPush.differences L
        (∑ w ∈ S, fun x => sign w * f w u x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, ?_⟩
    intro u
    simp [KostkaPush.differences,Function.HasFiniteSupport,Function.support]
  | insert w S hw ih =>
    obtain ⟨A,hA,hfA⟩ := hf w (Finset.mem_insert_self ..)
    obtain ⟨B,hB,hfB⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨A ++ B, fun h hh => (List.mem_append.mp hh).elim (hA h) (hB h), ?_⟩
    intro u
    rw [Finset.sum_insert hw, KostkaWeyl.diffs_add, KostkaWeyl.diffs_append,
      KostkaWeyl.diffs_append, KostkaWeyl.commute A B _, KostkaWeyl.diffs_scale]
    apply Function.HasFiniteSupport.add
    · apply KostkaWeyl.diffs_finite
      exact HasFiniteSupport.mul_right (fun _ => sign w) (hfA u)
    · exact KostkaWeyl.diffs_finite A (hfB u)

theorem uniform_affine_fibers {r : ℕ} {W A E U : Type*} [AddCommGroup A] [AddCommGroup E]
    (S : Finset W) (sign : W → ℤ) (M : W → ZVec r →+ A)
    (b : W → U → A) (π : W → ZVec r →+ (E × ℤ))
    (good : E → Prop) (closed : ∀ {a b}, good a → good b → good (a+b))
    (lf : ∀ w ∈ S, ∀ u, locallyFinite (π w) (fiber (M w) (b w u)))
    (pos : ∀ w ∈ S, ∀ h : NVec r, h ≠ 0 → M w (liftN h) = 0 →
      good ((π w (liftN h)).1) ∧ 0 ≤ (π w (liftN h)).2)
    (F : U → E → ℤ[X])
    (weyl : ∀ u, unpack (F u) = ∑ w ∈ S,
      (fun y => sign w * push (π w) (fiber (M w) (b w u)) y)) :
    ∃ T : List (E × ℤ[X]), (∀ t ∈ T, good t.1) ∧ ∀ u, ∃ N : E → ℤ[X],
      HasFiniteSupport N ∧ ∀ x, F u x = N x - evalTerms T (F u) x := by
  let g (w : W) (u : U) := push (π w) (fiber (M w) (b w u))
  let positive (a : E × ℤ) := good a.1 ∧ 0 ≤ a.2
  have individual (w : W) (hw : w ∈ S) :
      ∃ L : List (E × ℤ), (∀ h ∈ L, positive h) ∧
        ∀ u, HasFiniteSupport (KostkaPush.differences L (g w u)) := by
    obtain ⟨L, hL, hfin⟩ := KostkaProjection.projected_fiber (M w) (π w)
    refine ⟨L.map (fun h => π w (liftN h)), ?_, fun u => hfin _ (lf w hw u)⟩
    intro a ha
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ha
    exact pos w hw h (hL h hh).1 (hL h hh).2
  obtain ⟨L,hL,hfin⟩ := uniform_families S sign g positive individual
  obtain ⟨T,hT,hEval⟩ := KostkaWeyl.expansion good closed L (fun a ha => (hL a ha).1)
  refine ⟨T,hT,fun u => ⟨KostkaWeyl.weights L (F u), ?_, ?_⟩⟩
  · apply KostkaWeyl.finite_weights
    rw [KostkaWeyl.unpack_weights L (fun a ha => (hL a ha).2),weyl]
    exact hfin u
  · intro x
    rw [hEval]
    simp

end KostkaCombine

end

end

section


namespace KostkaRoot

open scoped BigOperators

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

noncomputable def heightMap (P : RootPairing ι ℚ M N) (b : P.Base) :
    P.rootSpan ℤ →ₗ[ℤ] ℤ := b.toWeightBasisInt.constr ℤ (fun _ => 1)

theorem heightMap_root (P : RootPairing ι ℚ M N) (b : P.Base) (i : ι) :
    heightMap P b (P.rootSpanMem ℤ i) = b.height i := by
  classical
  obtain ⟨z, _, _, he⟩ := b.exists_root_eq_sum_int i
  have hr : P.rootSpanMem ℤ i = ∑ j : b.support, z j.val • b.toWeightBasisInt j := by
    apply Subtype.ext
    rw [← Finset.sum_attach b.support (fun j => z j • P.root j)] at he
    simpa using he
  rw [hr, map_sum, b.height_eq_sum he]
  simp [heightMap]
  exact Finset.sum_attach _ _

variable {J : Type*} [Fintype J]

theorem mass_eq (P : RootPairing ι ℚ M N) (b : P.Base) (roots : J → ι)
    (u t : J → ℕ) (he : ∑ j, u j • P.root (roots j) = ∑ j, t j • P.root (roots j)) :
    ∑ j, (u j : ℤ) * b.height (roots j) = ∑ j, (t j : ℤ) * b.height (roots j) := by
  have he' : ∑ j, u j • P.rootSpanMem ℤ (roots j) = ∑ j, t j • P.rootSpanMem ℤ (roots j) := by
    apply Subtype.ext
    simpa using he
  have := congrArg (heightMap P b) he'
  simpa only [map_sum, map_nsmul, heightMap_root, nsmul_eq_mul] using this

theorem positive_decompositions_finite (P : RootPairing ι ℚ M N) (b : P.Base)
    (roots : J → ι) (hp : ∀ j, b.IsPos (roots j)) (v : M) :
    {u : J → ℕ | ∑ j, u j • P.root (roots j) = v}.Finite := by
  classical
  by_cases hh : ∃ t : J → ℕ, ∑ j, t j • P.root (roots j) = v
  · obtain ⟨t,ht⟩ := hh
    let C : ℤ := ∑ j, (t j : ℤ) * b.height (roots j)
    apply (Set.finite_Icc (0 : J → ℕ) (fun _ : J => C.toNat)).subset
    intro u hu
    refine ⟨fun i => Nat.zero_le _, fun j => ?_⟩
    have H := mass_eq P b roots u t (hu.trans ht.symm)
    have hnon (i : J) : 0 ≤ (u i : ℤ) * b.height (roots i) :=
      mul_nonneg (by positivity) (le_of_lt (hp i))
    have hi := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hnon i) (Finset.mem_univ j)
    have hp' : 1 ≤ b.height (roots j) := hp j
    have hj : (u j : ℤ) ≤ (u j : ℤ) * b.height (roots j) :=
      le_mul_of_one_le_right (by positivity) hp'
    dsimp [C]
    omega
  · apply Set.finite_empty.subset
    intro u hu
    exact (hh ⟨u,hu⟩).elim

theorem sum_eq_zero_iff (P : RootPairing ι ℚ M N) (b : P.Base)
    (roots : J → ι) (hp : ∀ j, b.IsPos (roots j)) (u : J → ℕ) :
    (∑ j, u j • P.root (roots j)) = 0 ↔ u = 0 := by
  constructor
  · intro h
    have he := mass_eq P b roots u 0 (by simpa using h)
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at he
    funext j
    have hj : 0 ≤ (u j : ℤ) := by positivity
    have hp' : 0 < b.height (roots j) := hp j
    have hi := Finset.single_le_sum
      (f := fun i => (u i : ℤ) * b.height (roots i))
      (fun i (_ : i ∈ Finset.univ) => mul_nonneg (by positivity) (le_of_lt (hp i))) (Finset.mem_univ j)
    rw [he] at hi
    change u j = 0
    by_contra H
    have uj : 0 < (u j : ℤ) := by omega
    exact (not_lt_of_ge hi) (mul_pos uj hp')
  · rintro rfl
    simp
end KostkaRoot

end

section

noncomputable section
open Function Classical
open scoped Polynomial
namespace KostkaNat
variable {J : Type*} [Fintype J]
def castVec (k : J → ℕ) : J → ℤ := fun i => k i
def toNat (z : J → ℤ) : J → ℕ := fun i => (z i).toNat
def extend (f : (J → ℕ) → ℤ[X]) (z : J → ℤ) : ℤ[X] :=
  if 0 ≤ z then f (toNat z) else 0
theorem ext_cast (f : (J → ℕ) → ℤ[X]) (k : J → ℕ) : extend f (castVec k) = f k := by
  have h : 0 ≤ castVec k := fun i => Int.natCast_nonneg _
  rw [extend, if_pos h]
  rfl

theorem ext_sub (f : (J → ℕ) → ℤ[X]) (k : J → ℕ) (s : J → ℤ) (hs : 0 ≤ s) :
    extend f (castVec k - s) = if toNat s ≤ k then f (k - toNat s) else 0 := by
  classical
  have h : 0 ≤ castVec k - s ↔ toNat s ≤ k := by
    constructor <;> intro h i <;> have hi := h i <;> have hp := hs i
    · change 0 ≤ (k i : ℤ) - s i at hi
      change (s i).toNat ≤ k i
      omega
    · change (s i).toNat ≤ k i at hi
      change 0 ≤ (k i : ℤ) - s i
      omega
  have hv : toNat (castVec k - s) = k - toNat s := by
    funext i
    have hi : 0 ≤ s i := hs i
    change ((k i : ℤ) - s i).toNat = k i - (s i).toNat
    omega
  simp [extend,h,hv]

def lower (f : (J → ℕ) → ℤ[X]) (k d : J → ℕ) : ℤ[X] :=
  if d ≤ k then f (k-d) else 0

def condensed : List ((J → ℤ) × ℤ[X]) → ((J → ℕ) →₀ ℤ[X])
  | [] => 0
  | (s,c)::L => Finsupp.single (toNat s) (-c) + condensed L

theorem condensed_eq (T : List ((J → ℤ) × ℤ[X])) (hT : ∀ t ∈ T, 0 ≤ t.1)
    (f : (J → ℕ) → ℤ[X]) (k : J → ℕ) :
    (condensed T).sum (fun d c => c * lower f k d) =
      -(T.map fun t => t.2 * extend f (castVec k - t.1)).sum := by
  classical
  induction T with
  | nil => simp [condensed]
  | cons a T ih =>
    rcases a with ⟨s,c⟩
    have hs := hT (s,c) (List.mem_cons_self ..)
    have hT' := fun t (ht : t ∈ T) => hT t (List.mem_cons_of_mem _ ht)
    rw [condensed, Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp), ih hT']
    by_cases hd : toNat s ≤ k <;> simp [ext_sub f k s hs, lower, hd] <;> ring

theorem condensed_zero (T : List ((J → ℤ) × ℤ[X])) (hT : ∀ t ∈ T, 0 ≤ t.1 ∧ t.1 ≠ 0) :
    (condensed T) 0 = 0 := by
  classical
  induction T with
  | nil => simp [condensed]
  | cons a T ih =>
    rcases a with ⟨s,c⟩
    have h := hT (s,c) (List.mem_cons_self ..)
    have hne : toNat s ≠ 0 := by
      intro he
      apply h.2
      funext i
      have hi := congrFun he i
      have h0 := h.1 i
      change (s i).toNat = 0 at hi
      change 0 ≤ s i at h0
      change s i = 0
      omega
    simp [condensed, Finsupp.single_apply, hne,
      ih (fun t ht => hT t (List.mem_cons_of_mem _ ht))]

theorem transfer {B : Type*} (F : B → (J → ℕ) → ℤ[X])
    (T : List ((J → ℤ) × ℤ[X])) (hT : ∀ t ∈ T, 0 ≤ t.1 ∧ t.1 ≠ 0)
    (h : ∀ b, ∃ N : (J → ℤ) → ℤ[X], HasFiniteSupport N ∧
      ∀ z, extend (F b) z = N z - (T.map fun t => t.2 * extend (F b) (z-t.1)).sum) :
    ∃ (S : Finset (J → ℕ)) (c : (J → ℕ) → ℤ[X]), 0 ∉ S ∧
      ∀ b, ∃ seeds : Finset (J → ℕ), ∀ k ∉ seeds,
        F b k = ∑ d ∈ S, if d ≤ k then c d * F b (k-d) else 0 := by
  classical
  refine ⟨(condensed T).support, condensed T, ?_, ?_⟩
  · simpa [Finsupp.mem_support_iff] using condensed_zero T hT
  · intro b
    obtain ⟨N,hN,hNf⟩ := h b
    refine ⟨(hN.image toNat).toFinset, ?_⟩
    intro k hk
    have hz : N (castVec k) = 0 := by
      by_contra hn
      apply hk
      apply (Set.Finite.mem_toFinset _).mpr
      exact ⟨castVec k, hn, rfl⟩
    have e := hNf (castVec k)
    rw [ext_cast,hz,zero_sub, ← condensed_eq T (fun t ht => (hT t ht).1)] at e
    rw [e]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro d hd
    simp [lower, mul_ite]

end KostkaNat
end

end

section

namespace KostkaNative

open scoped BigOperators
open Classical Function
open OMA.S_mo_489191

noncomputable section

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

abbrev Domain (P : RootPairing ι ℚ M N) (b : P.Base) :=
  (b.support → ℤ) × ((positive P b → ℤ) × (b.support → ℤ))

abbrev Degree (P : RootPairing ι ℚ M N) (b : P.Base) := (b.support → ℤ) × ℤ

def linearWeight {J : Type*} [Fintype J] (roots : J → M) : (J → ℤ) →+ M where
  toFun z := ∑ i, z i • roots i
  map_zero' := by simp
  map_add' x y := by simp [add_zsmul, Finset.sum_add_distrib]

def dynkin (P : RootPairing ι ℚ M N) (b : P.Base) : M →+ (b.support → ℚ) where
  toFun v i := P.coroot' i.val v
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def degreeMap (P : RootPairing ι ℚ M N) (b : P.Base) : Domain P b →+ Degree P b where
  toFun x := (x.1, ∑ i, x.2.1 i)
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib]

def affineMap (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) :
    Domain P b →+ (M × (b.support → ℚ)) where
  toFun x := (linearWeight (fun i : positive P b => P.root i.val) x.2.1 -
      w • linearWeight (fun i : b.support => P.root i.val) x.1,
      fun i => (x.2.2 i : ℚ) - dynkin P b (linearWeight (fun j : b.support => P.root j.val) x.1) i)
  map_zero' := by ext <;> simp
  map_add' _ _ := by
    apply Prod.ext
    · simp [smul_add, sub_add_sub_comm]
    · funext i; simp [sub_add_sub_comm]

def offset (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) (mu : M) : M × (b.support → ℚ) :=
  (w • (mu + rho P b) - (mu + rho P b), dynkin P b mu)

def fiber (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) (mu : M) (x : Domain P b) : ℤ :=
  if 0 ≤ x ∧ affineMap P b w x = offset P b w mu then 1 else 0

def castVec {J : Type*} (u : J → ℕ) : J → ℤ := fun j => u j

theorem wt_cast {J : Type*} [Fintype J] (roots : J → M) (u : J → ℕ) :
    linearWeight roots (castVec u) = ∑ j, u j • roots j := by simp [linearWeight, castVec]

theorem dominant_iff (P : RootPairing ι ℚ M N) (b : P.Base) (lam : M) :
    dominantIntegral P b lam ↔ ∃ s : b.support → ℕ, ∀ i, P.coroot' i.val lam = (s i : ℚ) := by
  constructor
  · intro h
    choose s hs using (fun i : b.support => h i.val i.property)
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩ i hi
    exact ⟨s ⟨i, hi⟩, hs ⟨i,hi⟩⟩

/-- A supported sum can be restricted to any injective parameterization that
contains the support. This form also covers empty and infinite supports. -/
theorem finsum_restrict {A B R : Type*} [AddCommMonoid R] (f : B → R) (e : A → B)
    (hinj : Injective e) (hs : ∀ x, f x ≠ 0 → x ∈ Set.range e) :
    (∑ᶠ x, f x) = ∑ᶠ a, f (e a) := by
  rw [← finsum_emb_domain' hinj (fun a => f (e a))]
  apply finsum_congr
  intro x
  split_ifs with hx
  · rw [Classical.choose_spec hx]
  · exact not_ne_iff.mp (mt (hs x) hx)

/-- A nonnegative signed lattice fiber consists of the root decompositions of
one shifted weight, with the uniquely specified simple-coroot slacks. -/
theorem affine_iff (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) (mu : M)
    (k : b.support → ℕ) (u : positive P b → ℕ) (s : b.support → ℤ) :
    affineMap P b w (castVec k, castVec u, s) = offset P b w mu ↔
    (∑ i : positive P b, u i • P.root i.val) =
        w • ((mu + shift P b k) + rho P b) - (mu + rho P b) ∧
    ∀ i : b.support, P.coroot' i.val (mu + shift P b k) = (s i : ℚ) := by
  change ((linearWeight _ (castVec u) - w • linearWeight _ (castVec k)),
    fun i => (s i : ℚ) - P.coroot' i.val (linearWeight _ (castVec k))) =
    (w • (mu + rho P b) - (mu + rho P b), fun i : b.support => P.coroot' i.val mu) ↔ _
  simp only [wt_cast, Prod.mk.injEq]
  change (_ - w • shift P b k = _ ∧ (fun i : b.support => (s i : ℚ) - P.coroot' i.val (shift P b k)) = _) ↔ _
  constructor
  · rintro ⟨hroot, hslack⟩
    constructor
    · rw [show mu + shift P b k + rho P b = (mu + rho P b) + shift P b k by abel, smul_add]
      have h := sub_eq_iff_eq_add.mp hroot
      rw [h]; abel
    · intro i
      have hi := congrFun hslack i
      simp only [map_add]
      linarith
  · rintro ⟨hroot,hslack⟩
    constructor
    · rw [show mu + shift P b k + rho P b = (mu + rho P b) + shift P b k by abel, smul_add] at hroot
      rw [hroot]; abel
    · funext i
      have hi := hslack i
      simp only [map_add] at hi
      linarith

/-- The coefficient of the q-partition polynomial counts decompositions with
prescribed total number of roots, each being counted once. -/
theorem qPartition_coeff (P : RootPairing ι ℚ M N) (b : P.Base) (v : M) (t : ℕ)
    (hf : {u : positive P b → ℕ | (∑ i : positive P b, u i • P.root i.val) = v}.Finite) :
    (qPartition P b v).coeff t = ∑ᶠ u : positive P b → ℕ,
      if (∑ i : positive P b, u i • P.root i.val) = v ∧ (∑ i, u i) = t then (1:ℤ) else 0 := by
  classical
  let term (u : positive P b → ℕ) : Polynomial ℤ :=
    if (∑ i : positive P b, u i • P.root i.val) = v then Polynomial.X ^ (∑ i, u i) else 0
  have hterm : Function.HasFiniteSupport term := by
    apply hf.subset
    intro u h
    by_contra hnot
    change ¬ (∑ i : positive P b, u i • P.root i.val) = v at hnot
    exact h (if_neg hnot)
  change Polynomial.lcoeff ℤ t (∑ᶠ u, term u) = _
  rw [map_finsum _ hterm]
  apply finsum_congr
  intro u
  by_cases hroot : (∑ i : positive P b, u i • P.root i.val) = v
  · simp only [term, if_pos hroot, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
      hroot, true_and, eq_comm (a := t)]
  · simp only [term, if_neg hroot, map_zero, hroot, false_and, if_false]

/-- A nonnegative integer vector uniquely identifies its vector of naturals. -/
theorem castVec_inj {J : Type*} : Injective (@castVec J) := by
  intro x y h; funext i
  have e : (x i : ℤ) = (y i : ℤ) := congrFun h i
  exact_mod_cast e

theorem castVec_toNat {J : Type*} (u : J → ℤ) (hu : 0 ≤ u) :
    castVec (fun i => (u i).toNat) = u := by
  funext i; exact Int.toNat_of_nonneg (hu i)

theorem castVec_nonneg {J : Type*} (u : J → ℕ) : 0 ≤ castVec u := by
  intro i; exact Int.natCast_nonneg _

def embed {I J : Type*} (k : I → ℕ) (s : I → ℕ) (u : J → ℕ) :
    (I → ℤ) × ((J → ℤ) × (I → ℤ)) := (castVec k, castVec u, castVec s)

theorem embed_injective {I J : Type*} (k s : I → ℕ) : Injective (@embed I J k s) := by
  intro u v h
  exact castVec_inj (congrArg (fun x => x.2.1) h)

/-- A coefficient of the pushed indicator is the q-partition coefficient,
with the native dominance restriction. -/
theorem push_eq (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) (mu : M)
    (k : b.support → ℕ) (t : ℕ)
    (hf : {u : positive P b → ℕ | (∑ i : positive P b, u i • P.root i.val) =
      w • ((mu + shift P b k) + rho P b) - (mu + rho P b)}.Finite) :
    KostkaPush.push (degreeMap P b) (fiber P b w mu) (castVec k, (t:ℤ)) =
      if dominantIntegral P b (mu + shift P b k) then
        (qPartition P b (w • ((mu + shift P b k) + rho P b) - (mu + rho P b))).coeff t
      else 0 := by
  classical
  let g := KostkaPush.piece (degreeMap P b) (fiber P b w mu) (castVec k, (t:ℤ))
  have active (x : Domain P b) (hx : g x ≠ 0) :
      (degreeMap P b x = (castVec k, (t:ℤ))) ∧ 0 ≤ x ∧ affineMap P b w x = offset P b w mu := by
    by_cases hd : degreeMap P b x = (castVec k, (t:ℤ))
    · refine ⟨hd, ?_⟩
      by_contra hh; exact hx (by simp [g, KostkaPush.piece, hd, fiber, hh])
    · exact False.elim (hx (by simp [g, KostkaPush.piece, hd]))
  have extract (x : Domain P b) (hx : g x ≠ 0) :
      ∃ (u : positive P b → ℕ) (s : b.support → ℕ), x = embed k s u ∧
        ∀ i : b.support, P.coroot' i.val (mu + shift P b k) = (s i : ℚ) := by
    obtain ⟨hd, hn, ha⟩ := active x hx
    let u := fun i => (x.2.1 i).toNat
    let s := fun i => (x.2.2 i).toNat
    have hk : x.1 = castVec k := congrArg Prod.fst hd
    have hu : castVec u = x.2.1 := castVec_toNat x.2.1 hn.2.1
    have hs : castVec s = x.2.2 := castVec_toNat x.2.2 hn.2.2
    have he : x = embed k s u := Prod.ext hk (Prod.ext hu.symm hs.symm)
    refine ⟨u,s,he,?_⟩
    rw [he] at ha
    have h := ((affine_iff P b w mu k u (castVec s)).mp ha).2
    simpa [castVec] using h
  change (∑ᶠ x, g x) = _
  split_ifs with hdom
  · obtain ⟨s,hs⟩ := (dominant_iff P b _).mp hdom
    have hrange (x : Domain P b) (hx : g x ≠ 0) : x ∈ Set.range (embed k s) := by
      obtain ⟨u,t',he,ht⟩ := extract x hx
      have hts : t' = s := by
        funext i; exact_mod_cast (ht i).symm.trans (hs i)
      exact ⟨u, hts ▸ he.symm⟩
    rw [finsum_restrict g (embed k s) (embed_injective k s) hrange, qPartition_coeff _ _ _ _ hf]
    apply finsum_congr
    intro u
    have heq : affineMap P b w (embed k s u) = offset P b w mu ↔
        (∑ i : positive P b, u i • P.root i.val) =
        w • ((mu + shift P b k) + rho P b) - (mu + rho P b) := by
      rw [embed,affine_iff]
      exact and_iff_left (by simpa [castVec] using hs)
    have hnonneg : (0 : Domain P b) ≤ embed k s u :=
      ⟨castVec_nonneg _,castVec_nonneg _,castVec_nonneg _⟩
    have hdeg : degreeMap P b (embed k s u) = (castVec k, (t:ℤ)) ↔ (∑ i, u i) = t := by
      change (castVec k, ∑ i, (u i : ℤ)) = (castVec k, (t:ℤ)) ↔ _
      simp [← Nat.cast_sum]
    by_cases hd : (∑ i, u i) = t <;>
      by_cases hu : (∑ i : positive P b, u i • P.root i.val) =
          w • ((mu + shift P b k) + rho P b) - (mu + rho P b) <;>
      simp only [g,KostkaPush.piece,fiber,hnonneg,true_and,heq,hdeg,hd,hu,
        if_true,if_false,and_self,true_and,false_and,and_false]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro x
    by_contra hx
    obtain ⟨_,s,_,hs⟩ := extract x hx
    exact hdom ((dominant_iff P b _).mpr ⟨s,hs⟩)

/-- With a fixed upper coordinate and a fixed total multiplicity, only a finite
box of multiplicities can contribute. The first block and the slack block are
then uniquely determined. -/
theorem local_finite (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) (mu : M) :
    KostkaPush.locallyFinite (degreeMap P b) (fiber P b w mu) := by
  classical
  intro y
  let f := KostkaPush.piece (degreeMap P b) (fiber P b w mu) y
  have active (x : Domain P b) (hx : x ∈ support f) :
      degreeMap P b x = y ∧ 0 ≤ x ∧ affineMap P b w x = offset P b w mu := by
    by_cases hd : degreeMap P b x = y
    · refine ⟨hd, ?_⟩
      by_contra hh; apply hx; simp only [f,KostkaPush.piece,hd,if_true,fiber,if_neg hh]
    · exact False.elim (hx (by simp only [f,KostkaPush.piece,if_neg hd]))
  refine Set.Finite.of_injOn (f := fun x : Domain P b => x.2.1) (t := Set.Icc 0 (fun _ => y.2)) ?_ ?_ (Set.finite_Icc _ _)
  · intro x hx
    obtain ⟨hd, hn, _⟩ := active x hx
    refine ⟨hn.2.1, fun i => ?_⟩
    have h := congrArg Prod.snd hd
    change (∑ j, x.2.1 j) = y.2 at h
    rw [← h]
    exact Finset.single_le_sum (fun j _ => hn.2.1 j) (Finset.mem_univ i)
  · intro x hx z hz heq
    obtain ⟨hxdeg,_,hxaff⟩ := active x hx
    obtain ⟨hzdeg,_,hzaff⟩ := active z hz
    have hk : x.1 = z.1 := congrArg (fun y : Degree P b => y.1) (hxdeg.trans hzdeg.symm)
    refine Prod.ext hk (Prod.ext heq ?_)
    funext i
    have h := congrFun (congrArg Prod.snd (hxaff.trans hzaff.symm)) i
    change (x.2.2 i : ℚ) - dynkin P b (linearWeight _ x.1) i =
      (z.2.2 i : ℚ) - dynkin P b (linearWeight _ z.1) i at h
    rw [hk] at h
    exact_mod_cast sub_left_inj.mp h

/-- The pushed fiber vanishes outside the nonnegative output orthant. -/
theorem push_nonneg_support (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup)
    (mu : M) (y : Degree P b) (h : KostkaPush.push (degreeMap P b) (fiber P b w mu) y ≠ 0) :
    0 ≤ y := by
  have hex : ∃ x, KostkaPush.piece (degreeMap P b) (fiber P b w mu) y x ≠ 0 := by
    by_contra! hn
    exact h (finsum_eq_zero_of_forall_eq_zero hn)
  obtain ⟨x,hx⟩ := hex
  by_cases hd : degreeMap P b x = y
  · have hf : fiber P b w mu x ≠ 0 := by simpa only [KostkaPush.piece,hd,if_true] using hx
    have hh : 0 ≤ x := by by_contra hn; exact hf (by simp only [fiber, hn, false_and, if_false])
    rw [← hd]
    exact ⟨hh.1,Finset.sum_nonneg fun i _ => hh.2.1 i⟩
  · exact False.elim (hx (by simp only [KostkaPush.piece,if_neg hd]))

def upper (P : RootPairing ι ℚ M N) (b : P.Base) [Fintype P.weylGroup]
    (mu : M) (x : b.support → ℤ) : Polynomial ℤ :=
  if 0 ≤ x then kostka P b (mu + shift P b (fun i => (x i).toNat)) mu else 0

theorem upper_cast (P : RootPairing ι ℚ M N) (b : P.Base) [Fintype P.weylGroup] (mu : M)
    (k : b.support → ℕ) : upper P b mu (castVec k) = kostka P b (mu + shift P b k) mu := by
  have hk : (fun i => ((castVec k) i).toNat) = k := by funext i; simp [castVec]
  simp only [upper,if_pos (castVec_nonneg k),hk]

def sign (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup) : ℤ :=
  (-1) ^ ((positive P b).filter (fun i => ¬ b.IsPos (w.val.toHom.indexEquiv i))).card

theorem signed_eq (P : RootPairing ι ℚ M N) (b : P.Base) [Fintype P.weylGroup] (mu : M)
    (hfin : ∀ v : M, {u : positive P b → ℕ | (∑ i : positive P b, u i • P.root i.val) = v}.Finite) :
    KostkaWeyl.unpack (upper P b mu) = ∑ w : P.weylGroup, fun y =>
      sign P b w * KostkaPush.push (degreeMap P b) (fiber P b w mu) y := by
  classical
  funext y
  simp only [Finset.sum_apply]
  by_cases hh : 0 ≤ y
  · rcases y with ⟨x,t⟩
    obtain ⟨hx,ht⟩ := hh
    change 0 ≤ x at hx
    change 0 ≤ t at ht
    let k := fun i => (x i).toNat
    have hk : castVec k = x := castVec_toNat x hx
    have hcast : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht
    have hpush (w : P.weylGroup) := push_eq P b w mu k t.toNat (hfin _)
    simp only [hk,hcast] at hpush
    simp only [KostkaWeyl.unpack, upper, ht, if_true, hx]
    change (kostka P b (mu + shift P b k) mu).coeff t.toNat = _
    by_cases hd : dominantIntegral P b (mu + shift P b k)
    · simp only [kostka, if_pos hd, Polynomial.finsetSum_coeff, hpush]
      apply Finset.sum_congr rfl
      intro w _
      have hs : Polynomial.C (sign P b w) = (-1 : Polynomial ℤ) ^
          ((positive P b).filter (fun i => ¬ b.IsPos (w.val.toHom.indexEquiv i))).card := by
        simp only [sign, map_pow, map_neg, map_one]
      simp only [← hs,Polynomial.coeff_C_mul,if_pos hd]
    · simp only [kostka, if_neg hd, Polynomial.coeff_zero, hpush, mul_zero, Finset.sum_const_zero]
  · have hz (w : P.weylGroup) : KostkaPush.push (degreeMap P b) (fiber P b w mu) y = 0 := by
      by_contra hf; exact hh (push_nonneg_support P b w mu y hf)
    simp only [hz, mul_zero, Finset.sum_const_zero]
    by_cases ht : 0 ≤ y.2
    · have hx : ¬0 ≤ y.1 := fun h => hh ⟨h,ht⟩
      simp only [KostkaWeyl.unpack,if_pos ht,upper,if_neg hx,Polynomial.coeff_zero]
    · simp only [KostkaWeyl.unpack,if_neg ht]

end
end KostkaNative

end

section


namespace KostkaTop
open Function Polynomial Classical
open scoped Polynomial
open OMA.S_mo_489191

noncomputable section
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

theorem positive_direction (P : RootPairing ι ℚ M N) (b : P.Base) (w : P.weylGroup)
    (x : KostkaNative.Domain P b) (hne : x ≠ 0) (hn : 0 ≤ x)
    (hM : KostkaNative.affineMap P b w x = 0) :
    (0 ≤ (KostkaNative.degreeMap P b x).1 ∧ (KostkaNative.degreeMap P b x).1 ≠ 0)
      ∧ 0 ≤ (KostkaNative.degreeMap P b x).2 := by
  classical
  refine ⟨⟨hn.1, ?_⟩,Finset.sum_nonneg fun i _ => hn.2.1 i⟩
  change x.1 ≠ 0
  intro hk
  apply hne
  have hroot := congrArg Prod.fst hM
  change KostkaNative.linearWeight _ x.2.1 - w • KostkaNative.linearWeight _ x.1 = 0 at hroot
  rw [hk,map_zero,smul_zero,sub_zero] at hroot
  let u : positive P b → ℕ := fun i => (x.2.1 i).toNat
  have hu : KostkaNative.castVec u = x.2.1 := KostkaNative.castVec_toNat _ hn.2.1
  rw [← hu,KostkaNative.wt_cast] at hroot
  have hu0 : u = 0 := (KostkaRoot.sum_eq_zero_iff P b (fun i : positive P b => i.val)
    (fun i => (Finset.mem_filter.mp i.property).2) u).mp hroot
  have hmult : x.2.1 = 0 := by rw [←hu,hu0]; rfl
  have hslack : x.2.2 = 0 := by
    funext i
    have hi := congrFun (congrArg Prod.snd hM) i
    change (x.2.2 i : ℚ) - KostkaNative.dynkin P b (KostkaNative.linearWeight _ x.1) i = 0 at hi
    simp only [hk, map_zero, Pi.zero_apply, sub_zero] at hi
    exact_mod_cast hi
  exact Prod.ext hk (Prod.ext hmult hslack)

theorem good_add {J : Type*} {x y : J → ℤ} (hx : 0 ≤ x ∧ x ≠ 0) (hy : 0 ≤ y ∧ y ≠ 0) :
    0 ≤ x+y ∧ x+y ≠ 0 := by
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  intro hxy
  apply hx.2
  funext i
  have hi := congrFun hxy i
  have ha := hx.1 i
  have hb := hy.1 i
  change x i + y i = 0 at hi
  change 0 ≤ x i at ha
  change 0 ≤ y i at hb
  change x i = 0
  omega

/-- The recurrence on natural simple-root displacement coordinates, deduced
directly from the signed q-Kostant multiplicity formula. -/
theorem fixedGroup (P : RootPairing ι ℚ M N) (b : P.Base) [P.IsReduced] [P.IsCrystallographic]
    [Fintype P.weylGroup] :
    ∃ (shifts : Finset (b.support → ℕ)) (c : (b.support → ℕ) → ℤ[X]), 0 ∉ shifts ∧
      ∀ mu : M, dominantIntegral P b mu →
        ∃ seeds : Finset (b.support → ℕ), ∀ k : b.support → ℕ, k ∉ seeds →
          kostka P b (mu + shift P b k) mu =
            ∑ d ∈ shifts, if d ≤ k then c d * kostka P b (mu + shift P b (k - d)) mu else 0 := by
  classical
  let E := b.support → ℤ
  let good (h : E) := 0 ≤ h ∧ h ≠ 0
  let ok (a : E × ℤ) := good a.1 ∧ 0 ≤ a.2
  let terms (w : P.weylGroup) (mu : M) := KostkaPush.push (KostkaNative.degreeMap P b)
    (KostkaNative.fiber P b w mu)
  have individual (w : P.weylGroup) (_ : w ∈ (Finset.univ : Finset P.weylGroup)) :
      ∃ L : List (E × ℤ), (∀ h ∈ L, ok h) ∧
        ∀ mu : M, HasFiniteSupport (KostkaPush.differences L (terms w mu)) := by
    obtain ⟨L,hL,hfin⟩ := KostkaBlocks.block_projection (KostkaNative.affineMap P b w)
      (KostkaNative.degreeMap P b)
    refine ⟨L.map (KostkaNative.degreeMap P b), ?_, ?_⟩
    · intro a ha
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp ha
      exact positive_direction P b w h (hL h hh).1 (hL h hh).2.1 (hL h hh).2.2
    · intro mu
      have same : KostkaBlocks.fiber (KostkaNative.affineMap P b w) (KostkaNative.offset P b w mu) =
          KostkaNative.fiber P b w mu := by
        funext x
        by_cases h : 0 ≤ x ∧ KostkaNative.affineMap P b w x = KostkaNative.offset P b w mu
        · simp [KostkaBlocks.fiber, KostkaNative.fiber, h]
        · simp [KostkaBlocks.fiber, KostkaNative.fiber, h]
      have H := hfin (KostkaNative.offset P b w mu)
      rw [same] at H
      exact H (KostkaNative.local_finite P b w mu)
  obtain ⟨L,hL,hfinite⟩ := KostkaCombine.uniform_families Finset.univ
    (KostkaNative.sign P b) terms ok individual
  obtain ⟨T,hT,hEval⟩ := KostkaWeyl.expansion good (fun h1 h2 => good_add h1 h2)
    L (fun a ha => (hL a ha).1)
  let F (mu : M) (k : b.support → ℕ) := kostka P b (mu + shift P b k) mu
  have ext (mu : M) : KostkaNat.extend (F mu) = KostkaNative.upper P b mu := rfl
  have hpoly (mu : M) : HasFiniteSupport
      (KostkaWeyl.weights L (KostkaNative.upper P b mu)) := by
    apply KostkaWeyl.finite_weights
    rw [KostkaWeyl.unpack_weights L (fun a ha => (hL a ha).2), KostkaNative.signed_eq P b mu]
    · exact hfinite mu
    · intro v
      exact KostkaRoot.positive_decompositions_finite P b (fun i : positive P b => i.val)
        (fun i => (Finset.mem_filter.mp i.property).2) v
  obtain ⟨S,c,hS,seeds⟩ := KostkaNat.transfer F T hT (by
    intro mu
    refine ⟨KostkaWeyl.weights L (KostkaNative.upper P b mu), hpoly mu, ?_⟩
    intro x
    rw [ext, hEval]
    change _ = _ + KostkaWeyl.evalTerms T (KostkaNative.upper P b mu) x -
      KostkaWeyl.evalTerms T (KostkaNative.upper P b mu) x
    simp)
  exact ⟨S,c,hS,fun mu _ => seeds mu⟩

end
end KostkaTop


end

theorem OMA.solution : type_of% @OMA.S_mo_489191.main := by
  exact @KostkaTop.fixedGroup
