import OMAStatements.S_mo_391742
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

section
namespace SubmaximalCofactors

open MvPolynomial
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I]

/-- Retain the monomials whose variables all belong to a prescribed finite set. -/
def cut (T : Finset I) (g : MvPolynomial I ℂ) : MvPolynomial I ℂ := by
  classical exact ∑ d ∈ g.support.filter (fun d => d.support ⊆ T), monomial d (coeff d g)

theorem coeff_cut (T : Finset I) (g : MvPolynomial I ℂ) (d : I →₀ ℕ)
    (hd : d.support ⊆ T) : coeff d (cut T g) = coeff d g := by
  classical
  by_cases hg : d ∈ g.support
  · simp [cut, coeff_sum, coeff_monomial, hg, hd]
  · have hc := MvPolynomial.notMem_support_iff.mp hg
    simp [cut, coeff_sum, coeff_monomial, hg, hc]

theorem eval_cut (T : Finset I) (g : MvPolynomial I ℂ) (v : I → ℂ) :
    eval v (cut T g) = eval (fun i => if i ∈ T then v i else 0) g := by
  classical
  conv_rhs => rw [g.as_sum]
  simp only [cut, map_sum, eval_monomial, Finsupp.prod, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : d.support ⊆ T
  · rw [if_pos h, eval_monomial]
    unfold Finsupp.prod
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [h hi]
  · obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp h
    rw [if_neg h, Finset.prod_eq_zero hi (by
      simp [hiT, zero_pow (Finsupp.mem_support_iff.mp hi)])]
    simp

variable {p : ℕ}
abbrev Vars (p : ℕ) := Fin p × Fin p

theorem card_rows_gt_of_vanishing {n : ℕ} (g : MvPolynomial (Vars p) ℂ)
    (hvan : ∀ A : Matrix (Fin p) (Fin p) ℂ, A.rank ≤ n →
      eval (fun t : Vars p => A t.1 t.2) g = 0) {d : Vars p →₀ ℕ} (hd : d ∈ g.support) :
    n < (d.support.image Prod.fst).card := by
  classical
  by_contra! h
  let S := d.support.image Prod.fst
  let T := Finset.univ.filter (fun t : Vars p => t.1 ∈ S)
  have hsub : d.support ⊆ T := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.fst ha⟩
  have hz : cut T g = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [eval_cut, map_zero]
    let A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j =>
      if (i,j) ∈ T then v (i,j) else 0
    apply hvan A
    refine (A.rank_le_card_of_support_subset S ?_).trans h
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ S at hi
    funext j
    simp [A, Matrix.row, T, hi]
  have hcoeff := coeff_cut T g d hsub
  rw [hz, coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm

theorem card_cols_gt_of_vanishing {n : ℕ} (g : MvPolynomial (Vars p) ℂ)
    (hvan : ∀ A : Matrix (Fin p) (Fin p) ℂ, A.rank ≤ n →
      eval (fun t : Vars p => A t.1 t.2) g = 0) {d : Vars p →₀ ℕ} (hd : d ∈ g.support) :
    n < (d.support.image Prod.snd).card := by
  classical
  by_contra! h
  let S := d.support.image Prod.snd
  let T := Finset.univ.filter (fun t : Vars p => t.2 ∈ S)
  have hsub : d.support ⊆ T := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd ha⟩
  have hz : cut T g = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [eval_cut, map_zero]
    let A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j =>
      if (i,j) ∈ T then v (i,j) else 0
    apply hvan A
    rw [← A.rank_transpose]
    refine (A.transpose.rank_le_card_of_support_subset S ?_).trans h
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ S at hi
    funext j
    simp [A, Matrix.row, T, hi]
  have hc := coeff_cut T g d hsub
  rw [hz, coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hd hc.symm

/-- Each supported monomial of a low-degree equation is a partial permutation:
it has the maximum possible number of distinct occupied rows and columns,
and every occurrence has exponent one. -/
theorem monomial_shape {n : ℕ} (g : MvPolynomial (Vars p) ℂ) (hdeg : g.totalDegree ≤ n+1)
    (hvan : ∀ A : Matrix (Fin p) (Fin p) ℂ, A.rank ≤ n →
      eval (fun t : Vars p => A t.1 t.2) g = 0) {d : Vars p →₀ ℕ} (hd : d ∈ g.support) :
    (d.support.image Prod.fst).card = n+1 ∧ (d.support.image Prod.snd).card = n+1 ∧
    d.support.card = n+1 ∧ (∀ t ∈ d.support, d t = 1) ∧
    Set.InjOn Prod.fst (↑d.support : Set (Vars p)) ∧
    Set.InjOn Prod.snd (↑d.support : Set (Vars p)) := by
  classical
  have hr := card_rows_gt_of_vanishing g hvan hd
  have hc := card_cols_gt_of_vanishing g hvan hd
  have hrs := Finset.card_image_le (s := d.support) (f := Prod.fst)
  have hcs := Finset.card_image_le (s := d.support) (f := Prod.snd)
  have hs : d.support.card ≤ ∑ t ∈ d.support, d t := by
    calc d.support.card = ∑ _t ∈ d.support, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum fun t ht => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
  have ht := (MvPolynomial.le_totalDegree hd).trans hdeg
  change (∑ t ∈ d.support, d t) ≤ n+1 at ht
  refine ⟨by omega, by omega, by omega, ?_, Finset.card_image_iff.mp (by omega),
      Finset.card_image_iff.mp (by omega)⟩
  intro t ht'
  by_contra hbad
  have high : 1 < d t := by have := Finsupp.mem_support_iff.mp ht'; omega
  have strict := Finset.sum_lt_sum (s := d.support) (f := fun _ => 1) (g := fun x => d x)
    (fun a ha => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)) ⟨t, ht', high⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at strict
  omega

end
end SubmaximalCofactors
end
section
namespace SubmaximalCofactors
open MvPolynomial
open scoped BigOperators Matrix
noncomputable section

theorem coeff_cut_all {I : Type*} [DecidableEq I] (T : Finset I) (g : MvPolynomial I ℂ)
    (d : I →₀ ℕ) : coeff d (cut T g) = if d.support ⊆ T then coeff d g else 0 := by
  classical
  by_cases h : d.support ⊆ T
  · simpa [h] using coeff_cut T g d h
  · simp [cut, coeff_sum, coeff_monomial, h]

def box {p : ℕ} (i j : Fin p) : Finset (Vars p) :=
  Finset.univ.filter fun t => t.1 ≠ i ∧ t.2 ≠ j

theorem box_iff {p : ℕ} (d : Vars p →₀ ℕ) (i j : Fin p) :
    d.support ⊆ box i j ↔ i ∉ d.support.image Prod.fst ∧ j ∉ d.support.image Prod.snd := by
  classical
  constructor
  · intro h
    constructor
    · intro hi
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp (h ht)).2.1 e
    · intro hj
      obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp (h ht)).2.2 e
  · rintro ⟨hi,hj⟩ t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fun he => hi (he ▸ Finset.mem_image_of_mem Prod.fst ht)),
      (fun he => hj (he ▸ Finset.mem_image_of_mem Prod.snd ht))⟩

theorem cut_decomp {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ)
    (hdeg : g.totalDegree ≤ n+1)
    (hvan : ∀ A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ, A.rank ≤ n →
      eval (fun t : Vars (n+2) => A t.1 t.2) g = 0) :
    g = ∑ i, ∑ j, cut (box i j) g := by
  classical
  ext d
  simp only [coeff_sum, coeff_cut_all, box_iff]
  by_cases hd : d ∈ g.support
  · obtain ⟨hr,hc,_⟩ := monomial_shape g hdeg hvan hd
    have unique (S : Finset (Fin (n+2))) (h : S.card = n+1) : ∃ a, Sᶜ = {a} := by
      apply Finset.card_eq_one.mp
      rw [Finset.card_compl, Fintype.card_fin, h]
      omega
    obtain ⟨i,hi⟩ := unique _ hr
    obtain ⟨j,hj⟩ := unique _ hc
    have ei (a) : a ∉ d.support.image Prod.fst ↔ a = i := by
      rw [← Finset.mem_compl, hi, Finset.mem_singleton]
    have ej (a) : a ∉ d.support.image Prod.snd ↔ a = j := by
      rw [← Finset.mem_compl, hj, Finset.mem_singleton]
    simp only [ei, ej, ite_and]
    simp
  · simp [MvPolynomial.notMem_support_iff.mp hd]

theorem totalDegree_cut_le {I : Type*} [DecidableEq I] (T : Finset I) (g : MvPolynomial I ℂ) :
    (cut T g).totalDegree ≤ g.totalDegree := by
  classical
  apply Finset.sup_le
  intro d hd
  apply MvPolynomial.le_totalDegree
  rw [mem_support_iff, coeff_cut_all] at hd
  split_ifs at hd with h
  · exact mem_support_iff.mpr hd
  · contradiction

def back {n : ℕ} (i : Fin (n+2)) (a : Fin (n+2)) : Fin (n+1) :=
  ((finSuccEquiv' i) a).getD 0

@[simp] theorem back_emb {n : ℕ} (i : Fin (n+2)) (a : Fin (n+1)) :
    back i (i.succAbove a) = a := by simp [back]

theorem emb_back {n : ℕ} (i a : Fin (n+2)) (ha : a ≠ i) :
    i.succAbove (back i a) = a := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ha
  simp

def minorPoly {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ) (i j : Fin (n+2)) :
    MvPolynomial (Vars (n+1)) ℂ :=
  rename (fun t : Vars (n+2) => (back i t.1, back j t.2)) (cut (box i j) g)

theorem minorPoly_degree {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ) (i j : Fin (n+2)) :
    (minorPoly g i j).totalDegree ≤ g.totalDegree :=
  (totalDegree_rename_le _ _).trans (totalDegree_cut_le _ _)

/-- The matrix inserting the basis elements in all coordinates except one. -/
def incl {n : ℕ} (i : Fin (n+2)) : Matrix (Fin (n+2)) (Fin (n+1)) ℂ :=
  Matrix.of fun a b => if i.succAbove b = a then 1 else 0

def pad {n : ℕ} (i j : Fin (n+2)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℂ := incl i * A * (incl j)ᵀ

theorem rank_pad_le {n : ℕ} (i j : Fin (n+2)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    (pad i j A).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

@[simp] theorem pad_pivot_left {n : ℕ} (i j b : Fin (n+2)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pad i j A i b = 0 := by
  simp [pad, incl, Matrix.mul_apply, Fin.succAbove_ne]

@[simp] theorem pad_pivot_right {n : ℕ} (i j a : Fin (n+2)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pad i j A a j = 0 := by
  simp [pad, incl, Matrix.mul_apply, Fin.succAbove_ne]

@[simp] theorem pad_emb {n : ℕ} (i j : Fin (n+2)) (a b : Fin (n+1)) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    pad i j A (i.succAbove a) (j.succAbove b) = A a b := by
  simp [pad, incl, Matrix.mul_apply, ite_mul, mul_ite]

theorem minorPoly_eval {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ) (i j : Fin (n+2))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    eval (fun t : Vars (n+1) => A t.1 t.2) (minorPoly g i j) =
      eval (fun t : Vars (n+2) => pad i j A t.1 t.2) g := by
  rw [minorPoly, eval_rename, eval_cut]
  congr 2
  funext t
  obtain ⟨a,b⟩ := t
  refine Fin.succAboveCases i ?_ (fun a => ?_) a
  · simp [box]
  · refine Fin.succAboveCases j ?_ (fun b => ?_) b
    · simp [box]
    · simp [box, Fin.succAbove_ne]

theorem eval_cut_minor {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ) (i j : Fin (n+2))
    (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
    eval (fun t : Vars (n+2) => A t.1 t.2) (cut (box i j) g) =
      eval (fun t : Vars (n+1) => A (i.succAbove t.1) (j.succAbove t.2)) (minorPoly g i j) := by
  rw [minorPoly, eval_rename, eval_cut, eval_cut]
  congr 2
  funext t
  by_cases h : t ∈ box i j
  · obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp h).2
    simp [h, emb_back _ _ hi, emb_back _ _ hj]
  · simp [h]

end
end SubmaximalCofactors
end
section
namespace SubmaximalCofactors
open MvPolynomial
open scoped BigOperators
noncomputable section

theorem rank_le_of_repeated_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i j : Fin (n+1)) (hij : i ≠ j) (heq : A i = A j) : A.rank ≤ n := by
  classical
  let S : Finset (Fin (n+1)) := Finset.univ.erase i
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  let f (a : Fin (n+1)) : S := if h : a ∈ S then ⟨a,h⟩ else ⟨j,hj⟩
  let B := A.submatrix (fun t : S => t.val) id
  have he : B.submatrix f id = A := by
    ext a b
    by_cases h : a = i
    · subst a
      simpa [B, f, S] using congrFun heq.symm b
    · simp [B, f, S, h]
  have hle := (B.rank_submatrix_le f id).trans B.rank_le_card_height
  rw [he, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hle
  exact hle

/-- A multilinear map realizing a squarefree monomial with exactly one entry in each row. -/
theorem monomial_multilinear {k : ℕ} (d : Vars k →₀ ℕ) (c : ℂ)
    (hr : (d.support.image Prod.fst).card = k)
    (he : ∀ t ∈ d.support, d t = 1)
    (hinj : Set.InjOn Prod.fst (↑d.support : Set (Vars k))) :
    ∃ F : MultilinearMap ℂ (fun _ : Fin k => Fin k → ℂ) ℂ,
      ∀ A : Matrix (Fin k) (Fin k) ℂ,
      F A = eval (fun t : Vars k => A t.1 t.2) (monomial d c) := by
  classical
  have hu : d.support.image Prod.fst = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp (by simpa using hr)
  have hall (i : Fin k) : ∃ t ∈ d.support, t.1 = i := by
    apply Finset.mem_image.mp
    rw [hu]
    exact Finset.mem_univ _
  choose cell hc hr' using hall
  let F := (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap
    (fun i => (LinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (cell i).2))
  refine ⟨c • F, ?_⟩
  intro A
  rw [eval_monomial]
  change c * (∏ i, A i (cell i).2) = c * ∏ t ∈ d.support, A t.1 t.2 ^ d t
  congr 1
  symm
  apply Finset.prod_bij (fun t _ => t.1) (fun t _ => Finset.mem_univ _)
    (fun a ha b hb h => hinj ha hb h) (fun i _ => ⟨cell i, hc i, hr' i⟩)
  intro t ht
  have hcell : cell t.1 = t := hinj (hc _) ht (hr' _)
  simp [he t ht, hcell]

theorem scalar_det_of_singular_vanishing {n : ℕ} (g : MvPolynomial (Vars (n+1)) ℂ)
    (hdeg : g.totalDegree ≤ n+1)
    (hvan : ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ, A.rank ≤ n →
      eval (fun t : Vars (n+1) => A t.1 t.2) g = 0) :
    ∃ c : ℂ, ∀ A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
      eval (fun t : Vars (n+1) => A t.1 t.2) g = c * A.det := by
  classical
  have hex (d : g.support) := monomial_shape g hdeg hvan d.property
  have hmulti (d : g.support) := monomial_multilinear d.val (coeff d g) (hex d).1
    (hex d).2.2.2.1 (hex d).2.2.2.2.1
  choose F hF using hmulti
  let T := ∑ d : g.support, F d
  have hT (A : Fin (n+1) → Fin (n+1) → ℂ) :
      T A = eval (fun t : Vars (n+1) => A t.1 t.2) g := by
    change (∑ d : g.support, F d) A = _
    rw [_root_.sum_apply]
    calc
      _ = ∑ d : g.support, eval (fun t : Vars (n+1) => A t.1 t.2) (monomial d.val (coeff d g)) :=
        Finset.sum_congr rfl fun d _ => hF d A
      _ = _ := ?_
    let J := fun d : Vars (n+1) →₀ ℕ =>
      eval (fun t : Vars (n+1) => A t.1 t.2) (monomial d (coeff d g))
    change (∑ d : g.support, J d.val) = _
    rw [Finset.sum_coe_sort g.support J]
    dsimp only [J]
    have H := congrArg (eval (fun t : Vars (n+1) => A t.1 t.2)) g.as_sum
    rw [map_sum] at H
    exact H.symm
  let alt : AlternatingMap ℂ (Fin (n+1) → ℂ) ℂ (Fin (n+1)) :=
    { T with
      map_eq_zero_of_eq' := fun A i j he hij => (hT A).trans (hvan A (rank_le_of_repeated_row A i j hij he)) }
  let b := Pi.basisFun ℂ (Fin (n+1))
  refine ⟨alt b, fun A => ?_⟩
  have H := congrArg (fun z : AlternatingMap ℂ (Fin (n+1) → ℂ) ℂ (Fin (n+1)) => z A)
    (alt.eq_smul_basis_det b)
  change alt A = (alt b) * (Pi.basisFun ℂ (Fin (n+1))).det A at H
  exact (hT A).symm.trans (H.trans (congrArg (fun z : ℂ => (alt b) * z)
    (Pi.basisFun_det_apply (R := ℂ) (ι := Fin (n+1)) (fun i j => A i j))))

end
end SubmaximalCofactors
end
section
namespace SubmaximalCofactors
open MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- In degree at most (n+1), the polynomials on ((n+2))-square matrices vanishing
on the rank-at-most-(n) locus are linear combinations of the submaximal minors. -/
theorem span_adj_succ {n : ℕ} (g : MvPolynomial (Vars (n+2)) ℂ)
    (hdeg : g.totalDegree ≤ n+1)
    (hvan : ∀ A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ, A.rank ≤ n →
      eval (fun t : Vars (n+2) => A t.1 t.2) g = 0) :
    ∃ ℓ : Matrix (Fin (n+2)) (Fin (n+2)) ℂ →ₗ[ℂ] ℂ,
      ∀ A, eval (fun t : Vars (n+2) => A t.1 t.2) g = ℓ (Matrix.adjugate A) := by
  classical
  have each (i j : Fin (n+2)) : ∃ c : ℂ, ∀ B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
      eval (fun t : Vars (n+1) => B t.1 t.2) (minorPoly g i j) = c * B.det := by
    apply scalar_det_of_singular_vanishing _ ((minorPoly_degree g i j).trans hdeg)
    intro B hB
    rw [minorPoly_eval]
    exact hvan _ ((rank_pad_le i j B).trans hB)
  choose c hc using each
  let ℓ : Matrix (Fin (n+2)) (Fin (n+2)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun B => ∑ i, ∑ j, (c i j * (-1 : ℂ)^((i : ℕ)+(j : ℕ))) * B j i
      map_add' := by intro X Y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r X; simp [Finset.mul_sum, mul_left_comm, mul_assoc] }
  refine ⟨ℓ, fun A => ?_⟩
  calc
    _ = ∑ i, ∑ j, eval (fun t : Vars (n+2) => A t.1 t.2) (cut (box i j) g) := by
      have H := congrArg (eval (fun t : Vars (n+2) => A t.1 t.2)) (cut_decomp g hdeg hvan)
      simpa only [map_sum] using H
    _ = ∑ i, ∑ j, c i j * (A.submatrix i.succAbove j.succAbove).det := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact (eval_cut_minor g i j A).trans (hc i j (A.submatrix i.succAbove j.succAbove))
    _ = ℓ A.adjugate := by
      change _ = ∑ i, ∑ j, _ * A.adjugate j i
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      let s := (-1 : ℂ)^((i : ℕ)+(j : ℕ))
      have h : s * s = 1 := by dsimp [s]; rw [← mul_pow]; simp
      change c i j * _ = (c i j * s) * (s * _)
      rw [mul_assoc, ← mul_assoc s, h, one_mul]

theorem span_adj {p : ℕ} (hp : 2 ≤ p) (g : MvPolynomial (Vars p) ℂ)
    (hdeg : g.totalDegree ≤ p-1)
    (hvan : ∀ A : Matrix (Fin p) (Fin p) ℂ, A.rank ≤ p-2 →
      eval (fun t : Vars p => A t.1 t.2) g = 0) :
    ∃ ℓ : Matrix (Fin p) (Fin p) ℂ →ₗ[ℂ] ℂ,
      ∀ A, eval (fun t : Vars p => A t.1 t.2) g = ℓ (Matrix.adjugate A) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n+2 := ⟨p-2, by omega⟩
  exact span_adj_succ g (by simpa using hdeg) (by simpa using hvan)

end
end SubmaximalCofactors
end
section
namespace SubmaxBridge

open Matrix
open scoped BigOperators

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℂ

private def oneHole {p : ℕ} (i : Fin p) : Mat p :=
  diagonal (fun j => if j = i then 0 else 1)

private theorem adj_oneHole {p : ℕ} (i : Fin p) :
    (oneHole i).adjugate = diagonal (fun j => if j = i then 1 else 0) := by
  classical
  rw [oneHole, adjugate_diagonal]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun k hk => if_neg (Finset.mem_erase.mp hk).1
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩) (if_pos rfl)

private theorem rank_oneHole {p : ℕ} (i : Fin p) :
    (oneHole i).rank = p - 1 := by
  classical
  rw [oneHole, rank_diagonal]
  simp only [ne_eq, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  simp

theorem rankOne_adjugate_projective {p : ℕ} (B : Mat p) (hr : B.rank = 1) :
    ∃ (X : Mat p) (c : ℂ), c ≠ 0 ∧ X.rank = p-1 ∧ c • X.adjugate = B := by
  classical
  obtain ⟨ls, rs, d, h⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal B
  let V := (ls.map TransvectionStruct.toMatrix).prod
  let U := (rs.map TransvectionStruct.toMatrix).prod
  have hV : V.det = 1 := TransvectionStruct.det_toMatrix_prod ls
  have hU : U.det = 1 := TransvectionStruct.det_toMatrix_prod rs
  have hV' : V.det ≠ 0 := hV ▸ one_ne_zero
  have hU' : U.det ≠ 0 := hU ▸ one_ne_zero
  change V * B * U = diagonal d at h
  have hcard : (Finset.univ.filter fun j => d j ≠ 0).card = 1 := by
    rw [← Fintype.card_subtype, ← rank_diagonal, ← h,
        rank_mul_eq_left_of_det_ne_zero _ _ hU', rank_mul_eq_right_of_det_ne_zero _ _ hV', hr]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hsing (j : Fin p) : d j ≠ 0 ↔ j = i := by
    have t := Finset.ext_iff.mp hi j
    simpa using t
  have hD : d i • (oneHole i).adjugate = V * B * U := by
    rw [adj_oneHole, h, ← diagonal_smul]
    congr 1
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, not_ne_iff.mp (mt (hsing j).1 hj)]
  refine ⟨U * oneHole i * V, d i, (hsing i).2 rfl, ?_, ?_⟩
  · rw [rank_mul_eq_left_of_det_ne_zero _ _ hV', rank_mul_eq_right_of_det_ne_zero _ _ hU',
        rank_oneHole]
  · rw [adjugate_mul_distrib, adjugate_mul_distrib, ← Matrix.mul_smul, ← Matrix.smul_mul, hD,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc V.adjugate V B, adjugate_mul, hV, one_smul, Matrix.one_mul,
      Matrix.mul_assoc, mul_adjugate, hU, one_smul, Matrix.mul_one]

theorem regular_adjugate_projective {p : ℕ} (hp : 2 ≤ p) (B : Mat p) (hb : B.det ≠ 0) :
    ∃ X : Mat p, p - 2 < X.rank ∧ ∃ c : ℂ, X.adjugate = c • B := by
  refine ⟨B.adjugate, ?_, _, adjugate_adjugate B (by simp; omega)⟩
  have hu : B.adjugate.det ≠ 0 := by
    rw [det_adjugate]; exact pow_ne_zero _ hb
  rw [rank_of_det_ne_zero hu, Fintype.card_fin]
  omega

/-- A simultaneous linear test on an adjugate cuts out the desired rank locus
only if its kernel misses both projective strata in the image of the adjugate. -/
theorem kernel_ranks {p m : ℕ} (hp : 2 ≤ p) (f : Mat p →ₗ[ℂ] (Fin m → ℂ))
    (hzero : ∀ A : Mat p, f A.adjugate = 0 → A.rank ≤ p-2) :
    (∀ B ∈ LinearMap.ker f, B.det = 0) ∧ (∀ B ∈ LinearMap.ker f, B.rank ≠ 1) := by
  classical
  refine ⟨?_, ?_⟩
  · intro B hB
    by_contra hd
    obtain ⟨X, hX, c, hc⟩ := regular_adjugate_projective hp B hd
    exact (not_le_of_gt hX) (hzero X (by rw [hc, map_smul, LinearMap.mem_ker.mp hB, smul_zero]))
  · intro B hB hr
    obtain ⟨X, c, hc, hX, heq⟩ := rankOne_adjugate_projective B hr
    have hz := LinearMap.mem_ker.mp hB
    rw [← heq, map_smul] at hz
    have hb := hzero X ((smul_eq_zero.mp hz).resolve_left hc)
    omega

/-- Rank-nullity and the cofactor representation reduce the problem to one
geometric bound on complex linear spaces of square matrices. -/
theorem equation_count {p m : ℕ} (hp : 2 ≤ p) (g : Fin m → MvPolynomial (Fin p × Fin p) ℂ)
    (hzero : ∀ A : Mat p,
      (∀ i, MvPolynomial.eval (fun ij : Fin p × Fin p => A ij.1 ij.2) (g i) = 0) ↔ A.rank ≤ p-2)
    (hcof : ∀ i, ∃ ℓ : Mat p →ₗ[ℂ] ℂ, ∀ A : Mat p,
      MvPolynomial.eval (fun ij : Fin p × Fin p => A ij.1 ij.2) (g i) = ℓ A.adjugate)
    (hgeom : ∀ L : Submodule ℂ (Mat p),
      (∀ A ∈ L, A.det = 0) → (∀ A ∈ L, A.rank ≠ 1) → Module.finrank ℂ L < (p-1)^2) :
    2*p ≤ m := by
  classical
  choose ℓ hℓ using hcof
  let f : Mat p →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi ℓ
  have hz (A : Mat p) (hf : f A.adjugate = 0) : A.rank ≤ p-2 := by
    apply (hzero A).mp
    intro i
    rw [hℓ i A]
    exact congrFun hf i
  obtain ⟨ha, hb⟩ := kernel_ranks hp f hz
  have hk := hgeom (LinearMap.ker f) ha hb
  have hsum := f.finrank_range_add_finrank_ker
  have hbound := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_matrix] at hsum
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hsum
  simp only [Module.finrank_pi, Fintype.card_fin] at hbound
  have t : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  nlinarith [sq_nonneg (p-1 : ℕ), Nat.succ_le_of_lt hk]

end SubmaxBridge
end
section
/-! An elementary dimension count for the cone of matrices of rank at most one. -/
namespace SubmaxSegre

open MvPolynomial
noncomputable section
variable {a b : ℕ}
abbrev Poly (a b : ℕ) := MvPolynomial (Fin a × Fin b) ℂ
abbrev Params (a b : ℕ) := MvPolynomial (Fin a ⊕ Fin b) ℂ

def mask (r c : ℕ) (u : Fin a ⊕ Fin b → ℂ) (ij : Fin a × Fin b) : ℂ :=
  (if ij.1.val < r then u (.inl ij.1) else 0) * (if ij.2.val < c then u (.inr ij.2) else 0)

def par (r c : ℕ) (ij : Fin a × Fin b) : Params a b :=
  (if ij.1.val < r then X (.inl ij.1) else 0) * (if ij.2.val < c then X (.inr ij.2) else 0)

def J (a b r c : ℕ) : Ideal (Poly a b) := RingHom.ker (aeval (par (a:=a) (b:=b) r c)).toRingHom

instance (r c : ℕ) : (J a b r c).IsPrime := by
  unfold J
  exact RingHom.ker_isPrime _

theorem eval_par (r c : ℕ) (u : Fin a ⊕ Fin b → ℂ) (p : Poly a b) :
    eval u (aeval (par r c) p) = eval (mask r c u) p := by
  change (aeval u : Params a b →ₐ[ℂ] ℂ) (aeval (par r c) p) = aeval (mask r c u) p
  have h : (aeval u).comp (aeval (par (a:=a) (b:=b) r c)) = aeval (mask r c u) := by
    ext ij
    simp only [AlgHom.comp_apply, aeval_X, par, mask, map_mul]
    split_ifs <;> simp
  exact AlgHom.congr_fun h p

theorem mem_J {r c : ℕ} {p : Poly a b} :
    p ∈ J a b r c ↔ ∀ u, eval (mask r c u) p = 0 := by
  change (aeval (par r c) p : Params a b) = 0 ↔ _
  constructor
  · intro h u
    rw [←eval_par, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro u
    rw [eval_par, h, map_zero]

theorem J_antitone {r R c C : ℕ} (hr : r ≤ R) (hc : c ≤ C) :
    J a b R C ≤ J a b r c := by
  intro p hp
  rw [mem_J] at hp ⊢
  intro u
  let v : Fin a ⊕ Fin b → ℂ := Sum.elim (fun i => if i.val < r then u (.inl i) else 0)
    (fun j => if j.val < c then u (.inr j) else 0)
  have hm : mask R C v = mask r c u := by
    funext ij
    simp only [mask, v, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp_all <;> omega
  rw [←hm]
  exact hp v

theorem X_in_J (r c : ℕ) (ij : Fin a × Fin b) :
    (X ij : Poly a b) ∈ J a b r c ↔ ¬ (ij.1.val < r ∧ ij.2.val < c) := by
  rw [mem_J]
  constructor
  · intro h ⟨hi,hj⟩
    have h' := h (fun _ => 1)
    simp [mask,hi,hj] at h'
  · intro h u
    simp only [eval_X, mask]
    split_ifs <;> simp_all

theorem J_lt_row (r c : ℕ) (hr : r < a) (hc : 0 < c) (hb : 0 < b) :
    J a b (r+1) c < J a b r c := by
  refine lt_iff_le_not_ge.mpr ⟨J_antitone (by omega) le_rfl, ?_⟩
  intro h
  let ij : Fin a × Fin b := (⟨r,hr⟩, ⟨0,hb⟩)
  have h1 : (X ij : Poly a b) ∈ J a b r c := (X_in_J _ _ _).2 (by simp [ij])
  have h2 := (X_in_J _ _ _).1 (h h1)
  simp [ij,hc] at h2

theorem J_lt_col (r c : ℕ) (hc : c < b) (hr : 0 < r) (ha : 0 < a) :
    J a b r (c+1) < J a b r c := by
  refine lt_iff_le_not_ge.mpr ⟨J_antitone le_rfl (by omega), ?_⟩
  intro h
  let ij : Fin a × Fin b := (⟨0,ha⟩, ⟨c,hc⟩)
  have h1 : (X ij : Poly a b) ∈ J a b r c := (X_in_J _ _ _).2 (by simp [ij])
  have h2 := (X_in_J _ _ _).1 (h h1)
  simp [ij,hr] at h2

abbrev Seg (a b : ℕ) := Poly a b ⧸ J a b a b

def Q (a b r c : ℕ) : Ideal (Seg a b) :=
  (J a b r c).map (Ideal.Quotient.mk (J a b a b))

theorem Q_prime {r c : ℕ} (hr : r ≤ a) (hc : c ≤ b) : (Q a b r c).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact J_antitone hr hc

theorem Q_strict {r r' c c' : ℕ} (hr : r ≤ a) (hc : c ≤ b) (hr' : r' ≤ a) (hc' : c' ≤ b)
    (h : J a b r c < J a b r' c') : Q a b r c < Q a b r' c' := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) ?_
  intro heq
  have e := (Ideal.map_eq_iff_sup_ker_eq_of_surjective _ Ideal.Quotient.mk_surjective).mp heq
  rw [Ideal.mk_ker, sup_eq_left.mpr (J_antitone hr hc), sup_eq_left.mpr (J_antitone hr' hc')] at e
  exact h.ne e

theorem height_step {r r' c c' : ℕ} (hr : r ≤ a) (hc : c ≤ b) (hr' : r' ≤ a) (hc' : c' ≤ b)
    (h : J a b r c < J a b r' c') :
    (Q a b r c).height + 1 ≤ (Q a b r' c').height := by
  let := Q_prime hr hc
  let := Q_prime hr' hc'
  exact Ideal.height_add_one_le_of_lt_of_isPrime (Q_strict hr hc hr' hc' h)

theorem height_rows (_ha : 0 < a) (hb : 0 < b) (k : ℕ) (hk : k < a) :
    (k : ℕ∞) ≤ (Q a b (a-k) b).height := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : a-(k+1) < a := by omega
    have heq : a-(k+1)+1 = a-k := by omega
    have h := J_lt_row (a:=a) (b:=b) (a-(k+1)) b hlt hb hb
    rw [heq] at h
    have hs := height_step (a:=a) (b:=b) (Nat.sub_le a k) le_rfl (Nat.sub_le a (k+1)) le_rfl h
    exact (add_le_add_left (ih (by omega)) 1).trans hs

theorem height_vertex (ha : 0 < a) (hb : 0 < b) :
    ((a-1+b : ℕ) : ℕ∞) ≤ (Q a b 1 0).height := by
  have hbase := height_rows (a:=a) (b:=b) ha hb (a-1) (by omega)
  have h1 : a - (a-1) = 1 := by omega
  rw [h1] at hbase
  have aux (k : ℕ) (hk : k ≤ b) : ((a-1+k : ℕ) : ℕ∞) ≤ (Q a b 1 (b-k)).height := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := J_lt_col (a:=a) (b:=b) 1 (b-(k+1)) (by omega) (by omega) ha
      have heq : b-(k+1)+1 = b-k := by omega
      rw [heq] at h
      have hs := height_step (a:=a) (b:=b) ha (Nat.sub_le b k) ha (Nat.sub_le b (k+1)) h
      exact (add_le_add_left (ih (by omega)) 1).trans hs
  simpa using aux b le_rfl

/-- On this coordinate ring, a system that cuts out just the cone vertex
requires at least the length of the explicit chain of coordinate-face ideals. -/
theorem equations_of_vertex {m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : Fin m → Poly a b)
    (ht : (J a b a b ⊔ Ideal.span (Set.range f)).radical = J a b 1 0) :
    a-1+b ≤ m := by
  classical
  let q := Ideal.Quotient.mk (J a b a b)
  let fs := Finset.univ.image (fun i => q (f i))
  have hspan : (Ideal.span (fs : Set (Seg a b))) = (Ideal.span (Set.range f)).map q := by
    rw [Ideal.map_span]
    congr 1
    ext v
    simp [fs]
  have hr : (Ideal.span (fs : Set (Seg a b))).radical = Q a b 1 0 := by
    change _ = (J a b 1 0).map q
    rw [← ht, Ideal.map_radical_of_surjective (f:=q) Ideal.Quotient.mk_surjective
      (by simp [q]),
      Ideal.map_sup]
    have hq : (J a b a b).map q = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).mpr (by simp [q])
    simp [hq, hspan]
  let := Q_prime (a:=a) (b:=b) ha (Nat.zero_le b)
  have hmin : Q a b 1 0 ∈ (Ideal.span (fs : Set (Seg a b))).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hr, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hu := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hf : fs.card ≤ m := by simpa [fs] using
    (Finset.card_image_le (f:=fun i : Fin m => q (f i)) (s:=Finset.univ))
  exact_mod_cast (height_vertex ha hb).trans (hu.trans (by exact_mod_cast hf : (fs.card : ℕ∞) ≤ m))

theorem minor_mem (i k : Fin a) (j l : Fin b) :
    (X (i,j) * X (k,l) - X (i,l) * X (k,j) : Poly a b) ∈ J a b a b := by
  rw [mem_J]
  intro u
  simp [mask, i.isLt,k.isLt,j.isLt,l.isLt]
  ring

theorem zeroLocus_J {z : Fin a × Fin b → ℂ} (hz : z ∈ zeroLocus ℂ (J a b a b)) :
    ∃ (u : Fin a → ℂ) (v : Fin b → ℂ), ∀ i j, z (i,j) = u i * v j := by
  classical
  by_cases h : ∀ ij, z ij = 0
  · exact ⟨0,0,fun i j => by simp [h]⟩
  push Not at h
  obtain ⟨⟨i₀,j₀⟩,hne⟩ := h
  refine ⟨fun i => z (i,j₀), fun j => z (i₀,j) / z (i₀,j₀), ?_⟩
  intro i j
  have hdet := hz _ (minor_mem i i₀ j j₀)
  simp only [map_sub, map_mul, aeval_X, sub_eq_zero] at hdet
  rw [← mul_div_assoc, eq_div_iff hne]
  exact hdet

theorem vertex_equations {m : ℕ} (ha : 0 < a) (hb : 0 < b) (f : Fin m → Poly a b)
    (h : ∀ (u : Fin a → ℂ) (v : Fin b → ℂ),
      (∀ i, eval (fun ij : Fin a × Fin b => u ij.1 * v ij.2) (f i) = 0) →
        ∀ i j, u i * v j = 0)
    (h0 : ∀ i, eval (fun _ => 0) (f i) = 0) : a-1+b ≤ m := by
  apply equations_of_vertex ha hb f
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  have hv : zeroLocus ℂ (J a b a b ⊔ Ideal.span (Set.range f)) = {0} := by
    ext z
    constructor
    · intro hz
      have hJ := zeroLocus_anti_mono (K:=ℂ)
        (show J a b a b ≤ J a b a b ⊔ Ideal.span (Set.range f) from le_sup_left) hz
      obtain ⟨u,v,huv⟩ := zeroLocus_J hJ
      have he : z = fun ij => u ij.1 * v ij.2 := by funext ⟨i,j⟩; exact huv i j
      have hc := h u v (fun i => by
        rw [← he]
        exact hz _ ((le_sup_right : Ideal.span (Set.range f) ≤ _) (Ideal.subset_span ⟨i,rfl⟩)))
      exact Set.mem_singleton_iff.mpr (funext fun ij => (huv ij.1 ij.2).trans (hc _ _))
    · rintro (rfl : z = 0)
      change _ ≤ RingHom.ker (eval (0 : Fin a × Fin b → ℂ))
      apply sup_le
      · intro p hp
        have hh := mem_J.mp hp (fun _ => 0)
        have hm : mask a b (fun _ : Fin a ⊕ Fin b => (0:ℂ)) = 0 := by
          funext ij
          simp [mask]
        rw [hm] at hh
        exact hh
      · apply Ideal.span_le.mpr
        rintro x ⟨i,rfl⟩
        exact h0 i
  rw [hv]
  ext p
  have hmask (u : Fin a ⊕ Fin b → ℂ) : mask 1 0 u = 0 := by
    funext ij
    simp [mask]
  simp [mem_J, hmask, mem_vanishingIdeal_iff]

abbrev Rect (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ

def linPoly (l : Rect a b →ₗ[ℂ] ℂ) : Poly a b :=
  ∑ i : Fin a, ∑ j : Fin b, C (l (Matrix.single i j 1)) * X (i,j)

theorem eval_linPoly (l : Rect a b →ₗ[ℂ] ℂ) (A : Rect a b) :
    eval (fun ij : Fin a × Fin b => A ij.1 ij.2) (linPoly l) = l A := by
  classical
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [Matrix.matrix_eq_sum_single A, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he : Matrix.single i j (A i j) = A i j • (Matrix.single i j (1:ℂ)) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, mul_comm]

/-- A rank-one-free rectangular complex matrix space has the Segre codimension bound. -/
theorem rectangular (ha : 0 < a) (hb : 0 < b) (L : Submodule ℂ (Rect a b))
    (hL : ∀ A ∈ L, A.rank ≠ 1) : Module.finrank ℂ L ≤ (a-1)*(b-1) := by
  classical
  let m := Module.finrank ℂ (Rect a b ⧸ L)
  let bas := Module.finBasis ℂ (Rect a b ⧸ L)
  let T : Rect a b →ₗ[ℂ] (Fin m → ℂ) := bas.equivFun.toLinearMap.comp L.mkQ
  let f (i : Fin m) := linPoly ((LinearMap.proj i).comp T)
  have val (i : Fin m) (A : Rect a b) :
      eval (fun ij : Fin a × Fin b => A ij.1 ij.2) (f i) = T A i := eval_linPoly _ _
  have hcount : a-1+b ≤ m := by
    apply vertex_equations ha hb f
    · intro u v he
      let A := Matrix.vecMulVec u v
      have ht : T A = 0 := by funext i; exact (val i A).symm.trans (he i)
      have hm : A ∈ L := by
        have hq : L.mkQ A = 0 := bas.equivFun.injective (ht.trans bas.equivFun.map_zero.symm)
        exact (Submodule.Quotient.mk_eq_zero L).mp hq
      have hrle := Matrix.rank_vecMulVec_le u v
      have hne := hL A hm
      have hr : A.rank = 0 := by change A.rank ≤ 1 at hrle; omega
      have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
      have hlin : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hbot
      have haz : A = 0 := by
        apply Matrix.toLin'.injective
        simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using hlin
      intro i j
      exact congrFun (congrFun haz i) j
    · intro i
      simpa using val i 0
  have hdim := L.finrank_quotient_add_finrank
  change m + Module.finrank ℂ L = _ at hdim
  rw [Module.finrank_matrix] at hdim
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hdim
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp only [Nat.succ_sub_one] at hcount ⊢
  nlinarith

end
end SubmaxSegre
end
section
namespace SubmaximalGeometry

open Matrix Module
open scoped Matrix BigOperators

variable {p : ℕ}
abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℂ
abbrev Vec (p : ℕ) := Fin p → ℂ

/-- Rank zero forces all entries to vanish; nonsingularity is equivalent to full rank. -/
theorem matrix_eq_zero_of_rank_zero (A : Mat p) (h : A.rank = 0) : A = 0 := by
  have hr : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  apply Matrix.ext_of_mulVec_single
  intro i
  have hm : A.mulVecLin (Pi.single i 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
  rw [Matrix.zero_mulVec]
  exact (show A.mulVecLin (Pi.single i 1) = 0 by simpa only [hr, Submodule.mem_bot] using hm)

theorem rank_lt_of_det_zero (A : Mat p) (hs : A.det = 0) : A.rank < p := by
  have hn : ¬IsUnit A := by simp [A.isUnit_iff_isUnit_det, hs]
  have hle : A.rank ≤ p := by simpa using A.rank_le_card_width
  refine lt_of_le_of_ne hle ?_
  intro he
  apply hn
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply (LinearMap.range_eq_top (f := A.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using he

/-- In dimension two every nonzero singular matrix has rank exactly one. -/
theorem two_by_two_space (L : Submodule ℂ (Mat 2))
    (hs : ∀ A ∈ L, A.det = 0) (hr : ∀ A ∈ L, A.rank ≠ 1) : L = ⊥ := by
  apply L.eq_bot_iff.mpr
  intro A hA
  apply matrix_eq_zero_of_rank_zero
  have hlt := rank_lt_of_det_zero A (hs A hA)
  have hne := hr A hA
  omega

end SubmaximalGeometry
end
section
open scoped Matrix Topology
open Filter Matrix Module
namespace SubmaximalGeometry

variable {p : ℕ}

private theorem exists_preimage_independent (A : Mat p) :
    ∃ x : Fin A.rank → Vec p, LinearIndependent ℂ (fun i => A *ᵥ x i) := by
  let b := Module.finBasis ℂ (LinearMap.range A.mulVecLin)
  choose x hx using fun i : Fin A.rank => (b i).property
  refine ⟨x, ?_⟩
  have he : (fun i => A *ᵥ x i) = (LinearMap.range A.mulVecLin).subtype ∘ b :=
    funext hx
  rw [he]
  exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

private theorem count_independent_in_range {n : ℕ} (A : Mat p) (u : Fin n → Vec p)
    (hu : LinearIndependent ℂ u) (hm : ∀ i, u i ∈ LinearMap.range A.mulVecLin) : n ≤ A.rank := by
  have incl : Submodule.span ℂ (Set.range u) ≤ LinearMap.range A.mulVecLin :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hm i)
  simpa only [Matrix.rank, finrank_span_eq_card hu, Fintype.card_fin] using Submodule.finrank_mono incl

private theorem nonzero_of_eventually {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ t : ℂ, t ≠ 0 ∧ P t := by
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem continuous_pencil_mulVec (A B : Mat p) (x : Vec p) :
    Continuous (fun t : ℂ => (A + t • B) *ᵥ x) := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
  fun_prop

/-- Rank cannot drop in a sufficiently small neighborhood along a matrix pencil. -/
theorem rank_persistence (A B : Mat p) :
    ∀ᶠ t : ℂ in 𝓝 0, A.rank ≤ (A + t • B).rank := by
  obtain ⟨x, hx⟩ := exists_preimage_independent A
  let u (t : ℂ) (i : Fin A.rank) : Vec p := (A + t • B) *ᵥ x i
  have hc : Continuous u := continuous_pi fun i => continuous_pencil_mulVec A B (x i)
  have hz : LinearIndependent ℂ (u 0) := by simpa [u] using hx
  filter_upwards [hc.continuousAt.tendsto hz.eventually] with t ht
  exact count_independent_in_range _ (u t) ht fun i => ⟨x i, rfl⟩

/-- The tangent-space condition at a matrix of maximal rank in a linear matrix space. -/
theorem tangent (L : Submodule ℂ (Mat p)) (A : Mat p) (hA : A ∈ L)
    (hmax : ∀ D ∈ L, D.rank ≤ A.rank)
    (B : Mat p) (hB : B ∈ L) (y : Vec p) (hy : A *ᵥ y = 0) :
    B *ᵥ y ∈ LinearMap.range A.mulVecLin := by
  classical
  by_contra hout
  obtain ⟨x, hx⟩ := exists_preimage_independent A
  let u (t : ℂ) : Fin (A.rank + 1) → Vec p := Fin.cons (B *ᵥ y)
    (fun i => (A + t • B) *ᵥ x i)
  have hc : Continuous u := continuous_pi fun i => Fin.cases
    (by simpa [u] using (continuous_const : Continuous (fun _ : ℂ => B *ᵥ y)))
    (fun j => by simpa [u] using continuous_pencil_mulVec A B (x j)) i
  have hz : LinearIndependent ℂ (u 0) := by
    simp only [u, zero_smul, add_zero, linearIndependent_finCons]
    refine ⟨hx, fun hm => hout (Submodule.span_le.mpr ?_ hm)⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, rfl⟩
  obtain ⟨t, ht, hind⟩ := nonzero_of_eventually (hc.continuousAt.tendsto hz.eventually)
  let D := A + t • B
  have hD : D ∈ L := L.add_mem hA (L.smul_mem t hB)
  have hm : ∀ i, u t i ∈ LinearMap.range D.mulVecLin := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h1 : D *ᵥ y ∈ LinearMap.range D.mulVecLin := ⟨y, rfl⟩
      have h2 : t • (B *ᵥ y) ∈ LinearMap.range D.mulVecLin := by
        simpa [D, Matrix.add_mulVec, Matrix.smul_mulVec, hy] using h1
      simpa [u, smul_smul, ht] using (LinearMap.range D.mulVecLin).smul_mem t⁻¹ h2
    · exact ⟨x j, rfl⟩
  have hlo := count_independent_in_range D _ hind hm
  have hhi := hmax D hD
  omega

/-- If evaluation at a kernel vector fills the image of a maximal-rank matrix,
every member of its evaluation kernel lands in the same image. -/
theorem common_image_of_evaluation (L : Submodule ℂ (Mat p)) (A : Mat p) (hA : A ∈ L)
    (hmax : ∀ D ∈ L, D.rank ≤ A.rank)
    (y : Vec p) (hy : A *ᵥ y = 0)
    (hfill : ∀ z ∈ LinearMap.range A.mulVecLin, ∃ D ∈ L, D *ᵥ y = z)
    (B : Mat p) (hB : B ∈ L) (hBy : B *ᵥ y = 0) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  obtain ⟨t, ht, hr⟩ := nonzero_of_eventually (rank_persistence A B)
  let C := A + t • B
  have hC : C ∈ L := L.add_mem hA (L.smul_mem t hB)
  have hCy : C *ᵥ y = 0 := by simp [C, Matrix.add_mulVec, Matrix.smul_mulVec, hy, hBy]
  have hCM : ∀ D ∈ L, D.rank ≤ C.rank := fun D hD => (hmax D hD).trans hr
  have incl : LinearMap.range A.mulVecLin ≤ LinearMap.range C.mulVecLin := by
    intro z hz
    obtain ⟨D, hD, rfl⟩ := hfill z hz
    exact tangent L C hC hCM D hD y hCy
  have heq := Submodule.eq_of_le_of_finrank_le incl (hmax C hC)
  rintro _ ⟨x, rfl⟩
  have hCx : C *ᵥ x ∈ LinearMap.range A.mulVecLin := heq ▸ (show C *ᵥ x ∈ LinearMap.range C.mulVecLin from ⟨x, rfl⟩)
  have hAx : A *ᵥ x ∈ LinearMap.range A.mulVecLin := ⟨x, rfl⟩
  have htx : t • (B *ᵥ x) ∈ LinearMap.range A.mulVecLin := by
    simpa [C, Matrix.add_mulVec, Matrix.smul_mulVec] using (LinearMap.range A.mulVecLin).sub_mem hCx hAx
  simpa [smul_smul, ht] using (LinearMap.range A.mulVecLin).smul_mem t⁻¹ htx

/-- A singular matrix space has a maximal-rank element with a nonzero kernel vector. -/
theorem exists_max_with_kernel (_hp : 2 ≤ p) (L : Submodule ℂ (Mat p))
    (hs : ∀ A ∈ L, A.det = 0) :
    ∃ A ∈ L, (∀ D ∈ L, D.rank ≤ A.rank) ∧ ∃ y : Vec p, y ≠ 0 ∧ A *ᵥ y = 0 := by
  classical
  let P (n : ℕ) := ∃ A ∈ L, A.rank = n
  have hz : P 0 := ⟨0, L.zero_mem, Matrix.rank_zero⟩
  obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (Nat.zero_le p) hz
  refine ⟨A, hA, ?_, ?_⟩
  · intro D hD
    rw [hr]
    exact Nat.le_findGreatest (by simpa using D.rank_le_card_width) (show P D.rank from ⟨D, hD, rfl⟩)
  · have hnu : ¬ IsUnit A := by simp [A.isUnit_iff_isUnit_det, hs A hA]
    have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hk =>
      hnu (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk))
    obtain ⟨y, hy, hne⟩ := (LinearMap.ker A.mulVecLin).ne_bot_iff.mp hker
    exact ⟨y, hne, hy⟩

end SubmaximalGeometry
end
section
namespace SubmaxRestriction

open Matrix Module
open scoped Matrix BigOperators
noncomputable section

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℂ
abbrev Vec (p : ℕ) := Fin p → ℂ

def RectangularBound : Prop :=
  ∀ (a b : ℕ), 0 < a → 0 < b → ∀ L : Submodule ℂ (Matrix (Fin a) (Fin b) ℂ),
    (∀ A ∈ L, A.rank ≠ 1) → finrank ℂ L ≤ (a-1)*(b-1)

variable {p : ℕ} (L : Submodule ℂ (Mat p)) (K H : Submodule ℂ (Vec p))

private def factored (A : L) (hk : K ≤ LinearMap.ker (A : Mat p).mulVecLin)
    (hh : LinearMap.range (A : Mat p).mulVecLin ≤ H) :
    (Vec p ⧸ K) →ₗ[ℂ] H :=
  K.liftQ ((A : Mat p).mulVecLin.codRestrict H (fun v => hh ⟨v,rfl⟩))
    (by
      intro v hv
      apply Subtype.ext
      exact hk hv)

private theorem recover (A : L) (hk : K ≤ LinearMap.ker (A : Mat p).mulVecLin)
    (hh : LinearMap.range (A : Mat p).mulVecLin ≤ H) :
    (H.subtype.comp (factored L K H A hk hh)).comp K.mkQ = (A : Mat p).mulVecLin := by
  ext v i; rfl

private theorem factored_rank (A : L) (hk : K ≤ LinearMap.ker (A : Mat p).mulVecLin)
    (hh : LinearMap.range (A : Mat p).mulVecLin ≤ H) :
    finrank ℂ (LinearMap.range (factored L K H A hk hh)) = (A : Mat p).rank := by
  rw [Matrix.rank, ← recover L K H A hk hh,
    LinearMap.range_comp_of_range_eq_top _ K.range_mkQ, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective H.subtype H.subtype_injective _).finrank_eq

/-- Restrict the codomain to H and factor out the common kernel K. Matrix ranks
and the dimension of the original matrix family survive these changes of basis. -/
theorem dimension_of_constraints (hrect : RectangularBound)
    (hK : ∀ A ∈ L, K ≤ LinearMap.ker A.mulVecLin)
    (hH : ∀ A ∈ L, LinearMap.range A.mulVecLin ≤ H)
    (havoid : ∀ A ∈ L, A.rank ≠ 1)
    (hpH : 0 < finrank ℂ H) (hpQ : 0 < finrank ℂ (Vec p ⧸ K)) :
    finrank ℂ L ≤ (finrank ℂ H - 1) * (finrank ℂ (Vec p ⧸ K) - 1) := by
  classical
  let F (A : L) := factored L K H A (hK A A.property) (hH A A.property)
  let fm : L →ₗ[ℂ] ((Vec p ⧸ K) →ₗ[ℂ] H) :=
    { toFun := F
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        funext i
        obtain ⟨v, rfl⟩ := K.mkQ_surjective x
        change (((A : Mat p) + (B : Mat p)) *ᵥ v) i = _
        rw [Matrix.add_mulVec]
        rfl
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        funext i
        obtain ⟨v, rfl⟩ := K.mkQ_surjective x
        change ((c • (A : Mat p)) *ᵥ v) i = _
        rw [Matrix.smul_mulVec]
        rfl }
  have inj : Function.Injective fm := by
    intro A B h
    apply Subtype.ext
    apply Matrix.toLin'.injective
    change (A : Mat p).mulVecLin = (B : Mat p).mulVecLin
    rw [← recover L K H A (hK A A.property) (hH A A.property),
        ← recover L K H B (hK B B.property) (hH B B.property)]
    exact congrArg (fun z => (H.subtype.comp z).comp K.mkQ) h
  let bH := Module.finBasis ℂ H
  let bQ := Module.finBasis ℂ (Vec p ⧸ K)
  let g := (LinearMap.toMatrix bQ bH).toLinearMap.comp fm
  have injg : Function.Injective g := (LinearMap.toMatrix bQ bH).injective.comp inj
  have rank_g (A : L) : (g A).rank = (A : Mat p).rank := by
    rw [Matrix.rank_eq_finrank_range_toLin (g A) bH bQ]
    change finrank ℂ (LinearMap.range (Matrix.toLin bQ bH (LinearMap.toMatrix bQ bH (fm A)))) = _
    rw [Matrix.toLin_toMatrix]
    exact factored_rank L K H A (hK A A.property) (hH A A.property)
  rw [← LinearMap.finrank_range_of_inj injg]
  apply hrect _ _ hpH hpQ
  rintro _ ⟨A,rfl⟩
  rw [rank_g]
  exact havoid A A.property


/-- A nonzero common kernel vector removes one column. -/
theorem bound_kernel_image (hrect : RectangularBound) (hp : 2 ≤ p)
    (y : Vec p) (hy : y ≠ 0) (H : Submodule ℂ (Vec p))
    (hk : ∀ A ∈ L, A *ᵥ y = 0) (hh : ∀ A ∈ L, LinearMap.range A.mulVecLin ≤ H)
    (ha : ∀ A ∈ L, A.rank ≠ 1) (hH : 0 < finrank ℂ H) :
    finrank ℂ L ≤ (finrank ℂ H - 1) * (p-2) := by
  let K := ℂ ∙ y
  have qdim : finrank ℂ (Vec p ⧸ K) = p-1 := by
    have t := K.finrank_quotient_add_finrank
    change finrank ℂ (Vec p ⧸ K) + finrank ℂ (ℂ ∙ y) = finrank ℂ (Fin p → ℂ) at t
    rw [finrank_span_singleton hy, Module.finrank_pi, Fintype.card_fin] at t
    omega
  have ksub (A) (hA : A ∈ L) : K ≤ LinearMap.ker A.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (hk A hA)
  have t := dimension_of_constraints L K H hrect ksub hh ha hH (by omega)
  rwa [qdim, Nat.sub_sub] at t

theorem bound_kernel (hrect : RectangularBound) (hp : 2 ≤ p)
    (y : Vec p) (hy : y ≠ 0) (hk : ∀ A ∈ L, A *ᵥ y = 0)
    (ha : ∀ A ∈ L, A.rank ≠ 1) :
    finrank ℂ L ≤ (p-1)*(p-2) := by
  have d : finrank ℂ (⊤ : Submodule ℂ (Vec p)) = p := by simp [Vec]
  have t := bound_kernel_image L hrect hp y hy ⊤ hk (by intros; exact le_top) ha (by omega)
  rwa [d] at t

end
end SubmaxRestriction
end
section
open Matrix Module
open scoped Matrix

namespace SubmaximalGeometry
noncomputable section

private theorem of_max_with_kernel {p : ℕ} (hp : 3 ≤ p)
    (L : Submodule ℂ (Mat p)) (hs : ∀ A ∈ L, A.det = 0)
    (ha : ∀ A ∈ L, A.rank ≠ 1) (A : Mat p) (hA : A ∈ L)
    (hmax : ∀ D ∈ L, D.rank ≤ A.rank)
    (y : Vec p) (hy : y ≠ 0) (hAy : A *ᵥ y = 0) :
    finrank ℂ L < (p-1)^2 := by
  classical
  have hrect : SubmaxRestriction.RectangularBound :=
    fun _ _ a b M hM => SubmaxSegre.rectangular a b M hM
  let e : L →ₗ[ℂ] Vec p :=
    { toFun := fun B => (B : Mat p) *ᵥ y
      map_add' := fun B C => Matrix.add_mulVec _ _ _
      map_smul' := fun c B => Matrix.smul_mulVec _ _ _ }
  let E := (LinearMap.ker e).map L.subtype
  have hE : finrank ℂ (LinearMap.ker e) = finrank ℂ E :=
    (Submodule.equivMapOfInjective L.subtype L.subtype_injective _).finrank_eq
  have ein (B : Mat p) (hB : B ∈ E) : B ∈ L ∧ B *ᵥ y = 0 := by
    obtain ⟨c, hc, rfl⟩ := hB
    exact ⟨c.property, hc⟩
  have eAvoid (B : Mat p) (hB : B ∈ E) : B.rank ≠ 1 := ha B (ein B hB).1
  have edim := SubmaxRestriction.bound_kernel E hrect (by omega) y hy
    (fun B hB => (ein B hB).2) eAvoid
  have erange : LinearMap.range e ≤ LinearMap.range A.mulVecLin := by
    rintro _ ⟨B, rfl⟩
    exact tangent L A hA hmax B B.property y hAy
  have lrank : finrank ℂ (LinearMap.range e) ≤ A.rank := Submodule.finrank_mono erange
  have arank := rank_lt_of_det_zero A (hs A hA)
  have decomp := e.finrank_range_add_finrank_ker
  rw [hE] at decomp
  by_contra! dense
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp
  have pred : p-1 = n+2 := by omega
  have two : p-2 = n+1 := by omega
  rw [pred, two] at edim
  rw [pred] at dense
  have lower : n+2 ≤ finrank ℂ (LinearMap.range e) := by nlinarith
  have eqRank : A.rank = n+2 := by omega
  have fill : LinearMap.range e = LinearMap.range A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le erange (by change A.rank ≤ _; omega)
  have cover (z : Vec p) (hz : z ∈ LinearMap.range A.mulVecLin) :
      ∃ D ∈ L, D *ᵥ y = z := by
    rw [← fill] at hz
    obtain ⟨B,hB⟩ := hz
    exact ⟨B,B.property,hB⟩
  have common (B : Mat p) (hB : B ∈ E) :
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin :=
    common_image_of_evaluation L A hA hmax y hAy cover B (ein B hB).1 (ein B hB).2
  have hpos : 0 < finrank ℂ (LinearMap.range A.mulVecLin) := by
    change 0 < A.rank
    omega
  have smaller := SubmaxRestriction.bound_kernel_image E hrect (by omega) y hy
    (LinearMap.range A.mulVecLin) (fun B hB => (ein B hB).2) common eAvoid hpos
  change finrank ℂ E ≤ (A.rank-1)*(p-2) at smaller
  rw [eqRank,two] at smaller
  have q : n+2-1 = n+1 := by omega
  rw [q] at smaller
  nlinarith

/-- A linear space of singular square matrices that avoids rank one has
strictly smaller dimension than the maximal rectangular avoidance bound. -/
theorem space_bound {p : ℕ} (hp : 2 ≤ p) (L : Submodule ℂ (Mat p))
    (hs : ∀ A ∈ L, A.det = 0) (hr : ∀ A ∈ L, A.rank ≠ 1) :
    finrank ℂ L < (p-1)^2 := by
  by_cases h : p = 2
  · subst p
    rw [two_by_two_space L hs hr, finrank_bot]
    decide
  · obtain ⟨A,hA,hmax,y,hy,hAy⟩ := exists_max_with_kernel hp L hs
    exact of_max_with_kernel (by omega) L hs hr A hA hmax y hy hAy

end
end SubmaximalGeometry
end

/-- A set-theoretic definition of the submaximal determinantal locus by equations
of total degree at most the minor size requires at least twice the matrix size. -/
theorem OMA.solution : type_of% @OMA.S_mo_391742.main := by
  intro p m hp g hdeg hz
  apply SubmaxBridge.equation_count hp g hz
  · intro i
    exact SubmaximalCofactors.span_adj hp (g i) (hdeg i)
      (fun A hA => (hz A).2 hA i)
  · exact SubmaximalGeometry.space_bound hp
