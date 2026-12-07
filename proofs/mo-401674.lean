import OMAStatements.S_mo_401674
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic

section
namespace ExteriorCone

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A translated unit ball eventually lies in any prescribed open cone and
outside any prescribed bounded set. -/
theorem far_ball (ξ : E) (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ z : E, ∀ x ∈ Metric.closedBall z 1,
      R < ‖x‖ ∧ dist (‖x‖⁻¹ • x) ξ < ε := by
  let t : ℝ := max (max R (2 / ε)) 0 + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hR : R ≤ t - 2 := by
    dsimp [t]; linarith [le_max_left R (2 / ε), le_max_left (max R (2 / ε)) 0]
  have hεt : 2 / ε ≤ t - 2 := by
    dsimp [t]; linarith [le_max_right R (2 / ε), le_max_left (max R (2 / ε)) 0]
  refine ⟨t • ξ, ?_⟩
  intro x hx
  have hdist : ‖x - t • ξ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have htξ : ‖t • ξ‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hξ, mul_one]
  have habs : |‖x‖ - t| ≤ 1 := by
    have h := abs_norm_sub_norm_le x (t • ξ)
    rw [htξ] at h
    exact h.trans hdist
  obtain ⟨hneg,hpos⟩ := abs_le.mp habs
  have hxpos : 0 < ‖x‖ := by
    have : 0 < 2 / ε := by positivity
    linarith
  refine ⟨by linarith, ?_⟩
  have he : ‖x‖ • (‖x‖⁻¹ • x - ξ) = (x - t • ξ) + (t - ‖x‖) • ξ := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul, sub_smul]
    abel
  have hl := norm_add_le (x - t • ξ) ((t - ‖x‖) • ξ)
  rw [← he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hxpos.le,
      norm_smul, Real.norm_eq_abs, hξ, mul_one, abs_sub_comm] at hl
  have hlt : 2 / ε < ‖x‖ := by linarith
  have hgt := (div_lt_iff₀ hε).mp hlt
  rw [dist_eq_norm]
  nlinarith [mul_lt_mul_of_pos_left (show (0:ℝ) < ε from hε) hxpos]

end ExteriorCone
end
section
namespace ExteriorBall
open Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace Laplacian

abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem second_nonpos {f : ℝ → ℝ} (h : IsLocalMax f 0)
    (hc : ContinuousAt f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hp
  have hl := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [h, hl] with x hx hy using le_antisymm hx hy
  have hd := he.deriv.deriv_eq
  exact hp.ne' (by simpa using hd)

private theorem direction_nonpos {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hx : IsLocalMax f x) (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let line (t : ℝ) := x + t • v
  have hlin (t : ℝ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id t).smul_const v).const_add x
  have h0 : line 0 = x := by simp [line]
  have hmax : IsLocalMax (f ∘ line) 0 :=
    (show IsLocalMax f (line 0) from h0 ▸ hx).comp_continuous (hlin 0).continuousAt
  have hcd : ContDiffAt ℝ 2 f (line 0) := h0 ▸ hf
  have hnear : deriv (f ∘ line) =ᶠ[𝓝 0] fun t => fderiv ℝ f (line t) v := by
    filter_upwards [(hlin 0).continuousAt.tendsto (hcd.eventually (by norm_num))] with t ht
    change ContDiffAt ℝ 2 f (line t) at ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hlin t)).deriv
  have hdiff := (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hsec := (hdiff.hasFDerivAt.comp_hasDerivAt 0 (hlin 0)).clm_apply (hasDerivAt_const 0 v)
  have hrow := second_nonpos hmax (hcd.continuousAt.comp (hlin 0).continuousAt)
  rw [hnear.deriv_eq] at hrow
  have H : deriv (fun t => fderiv ℝ f (line t) v) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
    simpa [Function.comp_def,h0] using hsec.deriv
  rwa [H] at hrow

private theorem laplacian_nonpos {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hx : IsLocalMax f x) : Laplacian.laplacian f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  simpa [iteratedFDeriv_two_apply] using direction_nonpos hf hx ((stdOrthonormalBasis ℝ E) i)

private theorem laplacian_dist_sq (z x : E) :
    Laplacian.laplacian (fun y : E => ‖y-z‖^2) x = 6 := by
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ basis]
  have H (i : Fin 3) : iteratedFDeriv ℝ 2 (fun y : E => ‖y-z‖^2) x ![basis i, basis i] = 2 := by
    rw [show (fun y : E => ‖y-z‖^2) = (fun y => (fun w : E => ‖w‖^2) (y + -z)) from rfl,
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun w : E => ‖w‖ ^ 2) 2 (-z) x, iteratedFDeriv_two_apply, fderiv_norm_sq]
    change fderiv ℝ ((2 : ℕ) • ((innerSL ℝ (E := E)) : E →L[ℝ] (E →L[ℝ] ℝ)) : E →L[ℝ] (E →L[ℝ] ℝ)) (x + -z) (basis i) (basis i) = 2
    rw [ContinuousLinearMap.fderiv]
    simp
    change ⟪basis i, basis i⟫_ℝ = 1
    simp
  norm_num [H]

theorem small_laplacian_impossible (u : E → ℝ) (z : E) (d : ℝ) (hd : 0 < d)
    (hreg : ∀ x ∈ Metric.closedBall z 1, ContDiffAt ℝ 2 u x)
    (hsmall : ∀ x ∈ Metric.closedBall z 1, |u x| < d / 48)
    (hlap : ∀ x ∈ Metric.closedBall z 1, d ≤ Laplacian.laplacian u x) : False := by
  let q : E → ℝ := fun y => ‖y-z‖^2
  let w : E → ℝ := u - (d / 12) • q
  have hq : ContDiff ℝ 2 q := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hw (x) (hx : x ∈ closedBall z 1) : ContDiffAt ℝ 2 w x :=
    (hreg x hx).sub (contDiffAt_const.smul hq.contDiffAt)
  have hz : z ∈ closedBall z (1:ℝ) := mem_closedBall_self (by norm_num)
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall z (1:ℝ)).exists_isMaxOn ⟨z,hz⟩
    (fun x hx => (hw x hx).continuousAt.continuousWithinAt)
  have hb : x ∈ ball z 1 := by
    rw [mem_ball]
    by_contra! h
    have he := le_antisymm (mem_closedBall.mp hx) h
    have hnorm : ‖x-z‖ = 1 := by simpa [dist_eq_norm] using he
    have hl := (abs_lt.mp (hsmall z hz)).1
    have hu := (abs_lt.mp (hsmall x hx)).2
    have hle := hm hz
    change u z - (d / 12) * ‖z-z‖^2 ≤ u x - (d / 12) * ‖x-z‖^2 at hle
    rw [hnorm,sub_self,norm_zero] at hle
    linarith
  have hmax : IsLocalMax w x :=
    hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)
  have ht := laplacian_nonpos (hw x hx) hmax
  have hsc : ContDiffAt ℝ 2 ((d / 12) • q) x := contDiffAt_const.smul hq.contDiffAt
  rw [show w = u - (d / 12) • q from rfl, (hreg x hx).laplacian_sub hsc, laplacian_smul (d / 12) hq.contDiffAt] at ht
  change Laplacian.laplacian u x - (d/12)*Laplacian.laplacian (fun y : E => ‖y-z‖^2) x ≤ 0 at ht
  rw [laplacian_dist_sq] at ht
  linarith [hlap x hx]

end ExteriorBall
end
section
open Set Metric
namespace ExteriorObstruction
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

section
variable
  (hmax : ∀ (u : Space → ℝ) (z : Space) (d : ℝ), 0 < d →
    (∀ x ∈ closedBall z 1, ContDiffAt ℝ 2 u x) →
    (∀ x ∈ closedBall z 1, |u x| < d / 48) →
    (∀ x ∈ closedBall z 1, d ≤ Laplacian.laplacian u x) → False)
  (hball : ∀ (ξ : Space), ‖ξ‖ = 1 → ∀ {ε : ℝ}, 0 < ε → ∀ R : ℝ,
    ∃ z : Space, ∀ x ∈ closedBall z 1, R < ‖x‖ ∧ dist (‖x‖⁻¹ • x) ξ < ε)

include hmax hball in
private theorem nonneg_forcing (u f : Space → ℝ)
    (hreg : ∀ x, 1 < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → |u x| < ε)
    (hf : ContinuousOn f (sphere 0 1))
    (heq : ∀ x : Space, 1 < ‖x‖ →
      -Laplacian.laplacian u x + u x / ‖x‖ ^ 2 = f (‖x‖⁻¹ • x))
    (ξ : Space) (hξ : ‖ξ‖=1) : 0 ≤ f ξ := by
  by_contra! hfneg
  let d := -f ξ / 4
  have hd : 0 < d := by dsimp [d]; linarith
  have hmem : ξ ∈ sphere 0 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
  obtain ⟨ε, hε, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf ξ hmem) d hd
  obtain ⟨R,hR⟩ := hdecay (d/48) (by positivity)
  obtain ⟨z,hz⟩ := hball ξ hξ hε (max R 1)
  have hn (x : Space) (hx : x ∈ closedBall z 1) : 1 < ‖x‖ := (le_max_right R 1).trans_lt (hz x hx).1
  have hu (x : Space) (hx : x ∈ closedBall z 1) : |u x| < d/48 :=
    hR x ((le_max_left R 1).trans_lt (hz x hx).1)
  apply hmax u z d hd (fun x hx => hreg x (hn x hx)) hu
  intro x hx
  have hpos := hn x hx
  have hnonzero : x ≠ 0 := by rintro rfl; simp only [norm_zero] at hpos; linarith
  have hang : ‖x‖⁻¹ • x ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right, norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg x),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnonzero)]
  have hdist := hclose hang (hz x hx).2
  rw [Real.dist_eq] at hdist
  have hup := (abs_lt.mp hdist).2
  have hlow : -(d/48) < u x / ‖x‖ ^ 2 := by
    have h1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    have hh : |u x / ‖x‖ ^ 2| ≤ |u x| := by
      rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
      exact div_le_self (abs_nonneg _) h1
    exact (abs_lt.mp (hh.trans_lt (hu x hx))).1
  have he := heq x hpos
  dsimp [d] at *
  linarith

include hmax hball in
theorem forcing_zero_from_balls (u f : Space → ℝ)
    (hreg : ∀ x, 1 < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → |u x| < ε)
    (hf : ContinuousOn f (sphere 0 1))
    (heq : ∀ x : Space, 1 < ‖x‖ →
      -Laplacian.laplacian u x + u x / ‖x‖ ^ 2 = f (‖x‖⁻¹ • x))
    (ξ : Space) (hξ : ‖ξ‖=1) : f ξ = 0 := by
  apply le_antisymm _ (nonneg_forcing hmax hball u f hreg hdecay hf heq ξ hξ)
  have hreg' (x : Space) (hx : 1 < ‖x‖) : ContDiffAt ℝ 2 (-u) x := (hreg x hx).neg
  have hdecay' (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → |(-u) x| < ε := by
    simpa using hdecay ε hε
  have heq' (x : Space) (hx : 1 < ‖x‖) :
      -Laplacian.laplacian (-u) x + (-u) x / ‖x‖ ^ 2 = (-f) (‖x‖⁻¹ • x) := by
    rw [InnerProductSpace.laplacian_neg]
    simp only [Pi.neg_apply, neg_neg, neg_div]
    linarith [heq x hx]
  simpa using nonneg_forcing hmax hball (-u) (-f) hreg' hdecay' hf.neg heq' ξ hξ

end
end
end ExteriorObstruction
end
section
namespace ExteriorObstruction

/-- A solution tending to zero in the exterior of the unit ball cannot have
nonzero continuous forcing that is constant on rays. -/
theorem forcing_zero (u f : Space → ℝ)
    (hreg : ∀ x, 1 < ‖x‖ → ContDiffAt ℝ 2 u x)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → |u x| < ε)
    (hf : ContinuousOn f (Metric.sphere 0 1))
    (heq : ∀ x : Space, 1 < ‖x‖ →
      -Laplacian.laplacian u x + u x / ‖x‖ ^ 2 = f (‖x‖⁻¹ • x))
    (ξ : Space) (hξ : ‖ξ‖ = 1) : f ξ = 0 :=
  forcing_zero_from_balls ExteriorBall.small_laplacian_impossible ExteriorCone.far_ball
    u f hreg hdecay hf heq ξ hξ

end ExteriorObstruction
end
section
namespace ExteriorIteration

open OMA.S_mo_401674 MeasureTheory Filter
open scoped ENNReal NNReal Topology

private theorem mem_boundary_iff (w : E) : w ∈ boundary ↔ ‖w‖ = 1 := by
  simp [boundary]

private theorem boundary_subset : boundary ⊆ exterior :=
  fun w hw => ((mem_boundary_iff w).1 hw).ge

private theorem direction_mem (x : E) (hx : 1 < ‖x‖) : ‖x‖⁻¹ • x ∈ boundary := by
  rw [mem_boundary_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (by linarith : ‖x‖ ≠ 0)]

private theorem homogeneous {u f h : E → ℝ} (hs : Solves u f h)
    (hf : ∀ w ∈ boundary, f w = 0) : Solves u (fun _ => 0) h := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, hs.2.2.2.2⟩
  intro x hx
  exact (hs.2.2.2.1 x hx).trans (hf _ (direction_mem x hx))

/-- The first two forced steps already rule out a nonzero initial solution. -/
theorem rigidity (forces : ∀ (u f h : E → ℝ), Solves u f h → ContinuousOn f boundary →
      ∀ w ∈ boundary, f w = 0)
    (h : E → ℝ) (u : ℕ → E → ℝ) (C : ℝ)
    (hC : IsLUB ((fun x => |u 0 x|) '' exterior) C)
    (h0 : UniqueSolution (u 0) (fun _ => 0) h)
    (h1 : UniqueSolution (u 1) (fun w => u 0 w - C) h)
    (hs : ∀ n : ℕ, UniqueSolution (u (n + 2)) (u (n + 1)) h) :
    ∀ n x, x ∈ exterior → u n x = 0 := by
  have t0 := forces _ _ _ h1.1
    ((h0.1.1.mono boundary_subset).sub continuousOn_const)
  have t1 := forces _ _ _ (hs 0).1 (h1.1.1.mono boundary_subset)
  have eq10 := h0.2 (u 1) (homogeneous h1.1 t0)
  obtain ⟨w, hw⟩ : boundary.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hC0 : C = 0 := by
    have hA := eq10 (boundary_subset hw)
    have hB := t1 w hw
    have hD := t0 w hw
    change u 0 w - C = 0 at hD
    change u 1 w = 0 at hB
    linarith
  have z0 (x : E) (hx : x ∈ exterior) : u 0 x = 0 := by
    have hb := hC.1 (Set.mem_image_of_mem (fun y : E => |u 0 y|) hx)
    change |u 0 x| ≤ C at hb
    exact abs_eq_zero.mp (le_antisymm (hC0 ▸ hb) (abs_nonneg _))
  intro n
  induction n with
  | zero => exact z0
  | succ n ih =>
    cases n with
    | zero => exact fun x hx => (eq10 hx).trans (z0 x hx)
    | succ k =>
      have eq := h0.2 _ (homogeneous (hs k).1 (fun w hw => ih w (boundary_subset hw)))
      exact fun x hx => (eq hx).trans (z0 x hx)

theorem bounds (u : ℕ → E → ℝ) (hu : ∀ n x, x ∈ exterior → u n x = 0) :
    (∃ K : ℝ≥0, ∀ n, eLpNorm (u n) 2 ((μH[2]).restrict boundary) ≤ (K : ℝ≥0∞)) ∧
    (∃ b : ℝ, ∀ n x, x ∈ exterior → b ≤ u n x) ∧
    (∃ v : E → ℝ, WeightedHolderConverges u v) := by
  refine ⟨⟨0, fun n => ?_⟩, ⟨0, fun n x hx => (hu n x hx).ge⟩, ⟨fun _ => 0, ?_⟩⟩
  · have hm : MeasurableSet boundary := Metric.isClosed_sphere.measurableSet
    have he : u n =ᵐ[(μH[2]).restrict boundary] (0 : E → ℝ) :=
      (ae_restrict_mem hm).mono (fun x hx => hu n x (boundary_subset hx))
    rw [eLpNorm_congr_ae he, eLpNorm_zero]
    exact le_rfl
  · intro ε _
    apply Eventually.of_forall
    intro n
    constructor
    · intro x hx
      simp [hu n x hx]
    · intro x hx y hy
      simp [hu n x hx, hu n y hy]

end ExteriorIteration
end
section
namespace ExteriorRobin
open OMA.S_mo_401674

/-- A vanishing exterior solution necessarily has zero prescribed Robin data. -/
theorem data_vanish {u f h : E → ℝ} (hs : Solves u f h)
    (hz : ∀ x ∈ exterior, u x = 0) : ∀ w ∈ boundary, h w = 0 := by
  intro w hw
  have hnorm : ‖w‖ = 1 := by simpa [boundary] using hw
  have hder := hs.2.2.2.2 w hw
  have hrad (r : ℝ) (hr : r ∈ Set.Ici (1 : ℝ)) : u (r • w) = 0 := by
    apply hz
    change 1 ≤ ‖r • w‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one hr), hnorm, mul_one]
    exact hr
  have he : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (h w - 5 * u w) (Set.Ici 1) 1 :=
    hder.congr_of_mem (fun r hr => (hrad r hr).symm) (by simp)
  have heq := he.derivWithin (uniqueDiffWithinAt_Ici 1)
  have hwzero := hz w (show w ∈ exterior from hnorm.ge)
  simpa [hwzero, derivWithin_const] using heq.symm

end ExteriorRobin
end

/-- Answer all three alternatives of the question on the closed exterior. -/
theorem OMA.solution : type_of% @OMA.S_mo_401674.main := by
  intro h _ u C hC h0 h1 hstep
  apply ExteriorIteration.bounds u
  apply ExteriorIteration.rigidity _ h u C hC h0 h1 hstep
  intro v f data hs hf w hw
  apply ExteriorObstruction.forcing_zero v f hs.2.1 hs.2.2.1 hf hs.2.2.2.1 w
  simpa [OMA.S_mo_401674.boundary] using hw
