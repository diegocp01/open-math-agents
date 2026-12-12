import OMAStatements.S_mo_227870

/-!
# Both questions on precompact entropy-flux divergences

Source: https://mathoverflow.net/questions/227870
Credit: @diegocp01 (agent: codex, model: gpt-6.3-astra)

Panov, https://www.math.ntnu.no/conservation/2007/009.pdf, uses the passage
from (34) to (35) in the proof of Theorem 4. Here we give the details for any
weakly convergent subsequence, without any nondegeneracy or H-measure hypothesis.

* Extend convergence against separated tests to integrable continuous-map-valued
  probes. The probability averages are contractions, uniformly over all fields.
* For the truncated flux, the spatial derivative of a smooth test supplies just
  such a probe. Hölder’s inequality also gives a uniform local dual bound.
  A Cauchy subsequence in the local dual norm therefore has a
  uniquely determined limit on every test, yielding norm convergence.
* A fixed Dirac field with a spatially discontinuous flux shows why the limit
  has to be subtracted, even if one merely wants decay without a rate.
-/

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions ContDiff
open OMA.S_mo_227870

namespace YoungFlux

noncomputable section

section Averages

variable {M : ℝ}

theorem avg_norm (ρ : ProbabilityMeasure (Band M)) (f : C(Band M, ℝ)) :
    ‖avg ρ f‖ ≤ ‖f‖ := by
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := (ρ : Measure (Band M)))
    (f := fun t => f t) (C := ‖f‖) (Eventually.of_forall f.norm_coe_le_norm)

theorem state_integrable (ρ : ProbabilityMeasure (Band M)) (f : C(Band M, ℝ)) :
    Integrable f (ρ : Measure (Band M)) := by
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem avg_add (ρ : ProbabilityMeasure (Band M)) (f g : C(Band M, ℝ)) :
    avg ρ (f + g) = avg ρ f + avg ρ g :=
  integral_add (state_integrable ρ f) (state_integrable ρ g)

theorem avg_sub (ρ : ProbabilityMeasure (Band M)) (f g : C(Band M, ℝ)) :
    avg ρ (f - g) = avg ρ f - avg ρ g :=
  integral_sub (state_integrable ρ f) (state_integrable ρ g)

theorem avg_continuous (ρ : ProbabilityMeasure (Band M)) :
    Continuous (avg ρ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul, avg_sub] using
    avg_norm ρ (f - g)

variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X]
variable {Ω : Opens X} {ν : X → ProbabilityMeasure (Band M)}

/-- Weak measurability also suffices when the continuous state test varies
measurably with the spatial point. -/
theorem avg_meas (hν : Young Ω ν) {f : X → C(Band M, ℝ)}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => avg (ν x) (f x)) (volume.restrict Ω) := by
  classical
  have hs : ∀ s : SimpleFunc X C(Band M, ℝ),
      AEStronglyMeasurable (fun x => avg (ν x) (s x)) (volume.restrict Ω) := by
    intro s
    induction s using SimpleFunc.induction' with
    | const c => exact hν c
    | @pcw f g s hs hf hg =>
      convert (AEStronglyMeasurable.piecewise hs hf.restrict hg.restrict) using 1
      funext x
      by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise_apply, hx]
  obtain ⟨g, ⟨s, hs'⟩, he⟩ := hf
  apply aestronglyMeasurable_of_tendsto_ae (f := fun i x => avg (ν x) (s i x))
    (u := atTop) (fun i => hs (s i))
  filter_upwards [he] with x hx
  rw [hx]
  exact ((avg_continuous (ν x)).tendsto _).comp (hs' x)

theorem avg_int (hν : Young Ω ν) {f : X → C(Band M, ℝ)} (hf : IntegrableOn f Ω) :
    IntegrableOn (fun x => avg (ν x) (f x)) Ω :=
  Integrable.mono hf (avg_meas hν hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => avg_norm (ν x) (f x))

/-- Uniform L¹ bound for changing a probe, independent of the Young measure. -/
theorem avg_error (hν : Young Ω ν) {f g : X → C(Band M, ℝ)}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    ‖(∫ x in Ω, avg (ν x) (f x)) - ∫ x in Ω, avg (ν x) (g x)‖ ≤
      ∫ x in Ω, ‖f x - g x‖ := by
  rw [← integral_sub (avg_int hν hf) (avg_int hν hg)]
  apply norm_integral_le_of_norm_le (Integrable.norm (Integrable.sub hf hg))
  exact Eventually.of_forall fun x => by
    simpa only [avg_sub, Pi.sub_apply] using avg_norm (ν x) (f x - g x)

end Averages

section WeakConvergence

variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X]
variable {M : ℝ} {Ω : Opens X}
variable {ν : ℕ → X → ProbabilityMeasure (Band M)} {ν₀ : X → ProbabilityMeasure (Band M)}

/-- Extend the separated tests in the definition of weak convergence to
L¹(Ω, C([-M,M])). The closure step uses the same error bound at both ends. -/
theorem weak_probe (hm : ∀ k, Young Ω (ν k)) (hm₀ : Young Ω ν₀)
    (hw : Weak Ω ν ν₀) {f : X → C(Band M, ℝ)} (hf : IntegrableOn f Ω) :
    Tendsto (fun k => ∫ x in Ω, avg (ν k x) (f x)) atTop
      (𝓝 (∫ x in Ω, avg (ν₀ x) (f x))) := by
  let J := fun (ρ : X → ProbabilityMeasure (Band M)) (g : X → C(Band M, ℝ)) =>
    ∫ x in Ω, avg (ρ x) (g x)
  let P := fun g : X → C(Band M, ℝ) =>
    Tendsto (fun k => J (ν k) g) atTop (𝓝 (J ν₀ g))
  change P f
  refine Integrable.induction (μ := volume.restrict (Ω : Set X)) P ?_ ?_ ?_ ?_ hf
  · intro c s hs hsfin
    have hI : IntegrableOn (s.indicator fun _ => (1 : ℝ)) Ω :=
      (integrable_indicator_iff hs).2 (integrableOn_const hsfin.ne)
    have he (ρ : X → ProbabilityMeasure (Band M)) :
        J ρ (s.indicator fun _ => c) =
          ∫ x in Ω, (s.indicator (fun _ => (1 : ℝ))) x * avg (ρ x) c := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ s <;> simp [hx, avg]
    unfold P
    simp_rw [he]
    exact hw c _ hI
  · intro g h _ hg hh hpg hph
    have he (ρ : X → ProbabilityMeasure (Band M)) (hρ : Young Ω ρ) :
        J ρ (g + h) = J ρ g + J ρ h := by
      simp only [J, Pi.add_apply, avg_add]
      exact integral_add (avg_int hρ hg) (avg_int hρ hh)
    change Tendsto (fun k => J (ν k) (g + h)) _ (𝓝 (J ν₀ (g + h)))
    rw [he ν₀ hm₀]
    exact (Tendsto.add hpg hph).congr' (Eventually.of_forall fun k => (he (ν k) (hm k)).symm)
  · apply isClosed_of_closure_subset
    intro g hg
    change Tendsto (fun k => J (ν k) g) _ (𝓝 (J ν₀ g))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.1 hg (ε / 3) (by positivity)
    have herr : (∫ x in Ω, ‖g x - h x‖) < ε / 3 := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm] at hdist
      refine lt_of_eq_of_lt (integral_congr_ae ?_) hdist
      filter_upwards [Lp.coeFn_sub g h] with x hx
      rw [hx]
      rfl
    have estimate (ρ : X → ProbabilityMeasure (Band M)) (hρ : Young Ω ρ) :
        dist (J ρ g) (J ρ h) < ε / 3 := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (avg_error hρ (L1.integrable_coeFn g) (L1.integrable_coeFn h)) herr
    have hph : P h := hh
    filter_upwards [Metric.tendsto_nhds.1 hph (ε / 3) (by positivity)] with k hk
    calc
      dist (J (ν k) g) (J ν₀ g) ≤ dist (J (ν k) g) (J (ν k) h) +
          dist (J (ν k) h) (J ν₀ h) + dist (J ν₀ h) (J ν₀ g) :=
        dist_triangle4 _ _ _ _
      _ < ε := by
        rw [dist_comm (J ν₀ h)]
        linarith [estimate (ν k) (hm k), estimate ν₀ hm₀]
  · intro g h he _ hpg
    have e (ρ : X → ProbabilityMeasure (Band M)) : J ρ g = J ρ h :=
      integral_congr_ae (he.mono fun x hx => congrArg (avg (ρ x)) hx)
    unfold P at *
    simp_rw [← e]
    exact hpg

end WeakConvergence

section SpatialTest

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Twice the maximal magnitude of the flux on the state interval. -/
def envelope (φ : X → C(ℝ, X)) (R : ℝ) (x : X) : ℝ :=
  ‖(φ x).restrict (Icc (-R) R)‖ + ‖(φ x).restrict (Icc (-R) R)‖

theorem probe_norm {M R : ℝ} (hR : M ≤ R) {p : ℝ} (hp : |p| ≤ R)
    (φ : X → C(ℝ, X)) (ψ : X → ℝ) (x : X) :
    ‖probe M φ p ψ x‖ ≤ envelope φ R x * ‖fderiv ℝ ψ x‖ := by
  let F := (φ x).restrict (Icc (-R) R)
  rw [mul_comm]
  change ‖probe M φ p ψ x‖ ≤ ‖fderiv ℝ ψ x‖ * (‖F‖ + ‖F‖)
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro z
  let u : Band R := ⟨max p (z : ℝ), (abs_le.mp hp).1.trans (le_max_left _ _),
    max_le (abs_le.mp hp).2 (z.property.2.trans hR)⟩
  let a : Band R := ⟨p, abs_le.mp hp⟩
  change ‖-(fderiv ℝ ψ x) (F u - F a)‖ ≤ _
  rw [norm_neg]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (F.norm_coe_le_norm u) (F.norm_coe_le_norm a))) (norm_nonneg _)

theorem probe_zero {M : ℝ} {φ : X → C(ℝ, X)} {p : ℝ} {ψ : X → ℝ} {x : X}
    (hx : x ∉ tsupport ψ) : probe M φ p ψ x = 0 := by
  have hzero : fderiv ℝ ψ x = 0 :=
    not_not.mp (fun h => hx (support_fderiv_subset ℝ (Function.mem_support.2 h)))
  ext z
  simp [probe, hzero]

variable [MeasureSpace X] [OpensMeasurableSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]

/-- On the support of ψ, the C([-M,M])-norm of the probe is bounded by
twice the product of the derivative norm and the local L² envelope taken
on a band large enough to include p. Outside the support it vanishes. -/
theorem probe_int {Ω U : Opens X} (hU : InteriorDomain U Ω)
    {φ : X → C(ℝ, X)} (hφ : Flux Ω φ) {M : ℝ} (hM : 0 < M)
    (p : ℝ) (ψ : 𝓓(U, ℝ)) : IntegrableOn (probe M φ p ψ) Ω := by
  let K := tsupport (ψ : X → ℝ)
  let R := max M |p|
  have hR : M ≤ R := le_max_left _ _
  have hp : |p| ≤ R := le_max_right _ _
  let a : Band R := ⟨p, abs_le.mp hp⟩
  let t : C(Band M, Band R) :=
    ⟨fun z => ⟨max p (z : ℝ), (abs_le.mp hp).1.trans (le_max_left _ _),
      max_le (abs_le.mp hp).2 (z.property.2.trans hR)⟩,
      (continuous_const.max continuous_subtype_val).subtype_mk _⟩
  let act : ((X →L[ℝ] ℝ) × C(Band R, X)) → C(Band M, ℝ) :=
    fun q => ⟨fun z => -q.1 (q.2 (t z) - q.2 a), by fun_prop⟩
  have hact : Continuous act := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [act, ContinuousMap.coe_mk]
    fun_prop
  have hK : K ⊆ Ω := ψ.tsupport_subset.trans (subset_closure.trans hU.2)
  have hf := hφ R (hM.trans_le hR) K ψ.hasCompactSupport hK
  have hd : MemLp (fderiv ℝ (ψ : X → ℝ)) 2 (volume.restrict K) :=
    (ψ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ)
  have hm : AEStronglyMeasurable (probe M φ p ψ) (volume.restrict K) :=
    hact.comp_aestronglyMeasurable (hd.1.prodMk hf.1)
  have hi : IntegrableOn (probe M φ p ψ) K := by
    refine ((hf.norm.add hf.norm).integrable_mul hd.norm).mono' hm ?_
    exact Eventually.of_forall fun x => probe_norm hR hp φ ψ x
  apply Integrable.integrableOn
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (f := probe M φ p ψ) (s := K) (μ := volume) hi ?_
  exact fun _ hx => probe_zero hx

theorem test_energy {U : Opens X} (ψ : 𝓓(U, ℝ)) (K : Set X) :
    Real.sqrt (∫ x in K, ‖fderiv ℝ (ψ : X → ℝ) x‖ ^ 2) ≤ hOne (ψ : X → ℝ) := by
  have hd : MemLp (fderiv ℝ (ψ : X → ℝ)) 2 volume :=
    (ψ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ)
  have ht : MemLp (ψ : X → ℝ) 2 volume :=
    ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  apply Real.sqrt_le_sqrt
  refine (setIntegral_le_integral hd.norm.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)).trans ?_
  exact integral_mono hd.norm.integrable_sq (ht.integrable_sq.add hd.norm.integrable_sq)
    (fun x => le_add_of_nonneg_left (sq_nonneg _))

/-- A single bound works for all probability fields on the given band and
for all thresholds with |p| ≤ R. This verifies actual local H⁻¹ membership. -/
theorem uniform_estimate {Ω U : Opens X} (hU : InteriorDomain U Ω)
    {φ : X → C(ℝ, X)} (hφ : Flux Ω φ) {M R : ℝ} (hM : 0 < M) (hR : M ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, |p| ≤ R → ∀ ν : X → ProbabilityMeasure (Band M), Young Ω ν →
      ∀ ψ : 𝓓(U, ℝ), |divFlux Ω φ p ν ψ| ≤ C * hOne (ψ : X → ℝ) := by
  let K := closure (U : Set X)
  let E := envelope φ R
  have hf := hφ R (hM.trans_le hR) K hU.1 hU.2
  have hE : MemLp E 2 (volume.restrict K) := hf.norm.add hf.norm
  refine ⟨Real.sqrt (∫ x in K, E x ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro p hp ν hν ψ
  let D := fun x => ‖fderiv ℝ (ψ : X → ℝ) x‖
  have hd : MemLp D 2 (volume.restrict K) :=
    ((ψ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (ψ.hasCompactSupport.fderiv ℝ)).norm
  have he : 0 ≤ᵐ[volume.restrict K] E :=
    Eventually.of_forall fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd0 : 0 ≤ᵐ[volume.restrict K] D := Eventually.of_forall fun _ => norm_nonneg _
  have hCS : (∫ x in K, E x * D x) ≤
      Real.sqrt (∫ x in K, E x ^ 2) * Real.sqrt (∫ x in K, D x ^ 2) := by
    have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      he hd0 (by simpa only [ENNReal.ofReal_ofNat] using hE)
      (by simpa only [ENNReal.ofReal_ofNat] using hd)
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hc
  let G := fun x => avg (ν x) (probe M φ p ψ x)
  have hs : ∀ x ∉ K, G x = 0 := by
    intro x hx
    have hz : x ∉ tsupport (ψ : X → ℝ) := fun h => hx (subset_closure (ψ.tsupport_subset h))
    simp [G, probe_zero hz, avg]
  have hloc : (∫ x in Ω, G x) = ∫ x in K, G x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hs x (fun h => hx (hU.2 h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  change |∫ x in Ω, G x| ≤ _
  rw [hloc, ← Real.norm_eq_abs]
  have hG : IntegrableOn G K :=
    (avg_int hν (probe_int hU hφ hM p ψ)).mono_set hU.2
  refine (norm_integral_le_integral_norm G).trans ?_
  refine (integral_mono hG.norm (hE.integrable_mul hd) ?_).trans ?_
  · exact fun x => (avg_norm (ν x) _).trans (probe_norm hR hp φ ψ x)
  · exact hCS.trans (mul_le_mul_of_nonneg_left (test_energy ψ K) (Real.sqrt_nonneg _))

theorem dual_bound {Ω U : Opens X} (hU : InteriorDomain U Ω)
    {φ : X → C(ℝ, X)} (hφ : Flux Ω φ) {M : ℝ} (hM : 0 < M)
    (p : ℝ) {ν : X → ProbabilityMeasure (Band M)} (hν : Young Ω ν) :
    DualBound U (divFlux Ω φ p ν) := by
  obtain ⟨C, hC, h⟩ := uniform_estimate hU hφ hM (le_max_left M |p|)
  exact ⟨C, hC, h p (le_max_right _ _) ν hν⟩

end SpatialTest

section Compactness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]

/-- Pass to a Cauchy subsequence of any purported bad subsequence. Fix its
first sufficiently late index, and let the other index tend to infinity.
The same bound then holds for all tests at that first index. -/
theorem upgrade {Ω : Opens X} {T : ℕ → (X → ℝ) → ℝ} {L : (X → ℝ) → ℝ}
    (hc : Precompact Ω T) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (ht : ∀ U : Opens X, InteriorDomain U Ω → ∀ ψ : 𝓓(U, ℝ),
      Tendsto (fun r => T (σ r) ψ) atTop (𝓝 (L ψ))) :
    Vanishes Ω (fun r ψ => T (σ r) ψ - L ψ) := by
  intro U hU ε hε
  by_contra h
  obtain ⟨b, hb, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨τ, hτ, hC⟩ := (hc U hU).2 (σ ∘ b) (hσ.comp hb)
  obtain ⟨N, hN⟩ := hC ε hε
  apply hbad (τ N)
  intro ψ
  have hd := (ht U hU ψ).comp (hb.comp hτ).tendsto_atTop
  apply le_of_tendsto (tendsto_const_nhds.sub hd).abs
  exact (eventually_ge_atTop N).mono fun j hj => hN N le_rfl j hj ψ

end Compactness

section Example

/-- The one-dimensional flux u 1_(0,1](x). -/
def slab (x : ℝ) : C(ℝ, ℝ) :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => ContinuousMap.id ℝ) x

lemma slab_restrict (R : ℝ) : (fun x => (slab x).restrict (Icc (-R) R)) =
    (Ioc (0 : ℝ) 1).indicator (fun _ => (ContinuousMap.id ℝ).restrict (Icc (-R) R)) := by
  funext x
  unfold slab
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

lemma slab_mem {E : Type} [NormedAddCommGroup E] (c : E) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    MemLp ((Ioc (0 : ℝ) 1).indicator (fun _ => c)) 2 μ :=
  MemLp.indicator measurableSet_Ioc (memLp_const c)

theorem slab_flux : Flux ⊤ slab := by
  intro R _ K hK _
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  rw [slab_restrict]
  exact slab_mem ((ContinuousMap.id ℝ).restrict (Icc (-R) R)) (volume.restrict K)

def unitAtom : ProbabilityMeasure (Band 1) :=
  ⟨Measure.dirac (⟨1, by norm_num⟩ : Band 1), inferInstance⟩

/-- At p = 0 the divergence of this flux is the difference of point masses
at the two endpoints, so it detects a bump separating them. -/
theorem slab_eval (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    divFlux ⊤ slab 0 (fun _ => unitAtom) ψ = ψ 0 - ψ 1 := by
  have he : (fun x => avg unitAtom (probe 1 slab 0 ψ x)) =
      (Ioc (0 : ℝ) 1).indicator (fun x => -deriv ψ x) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;>
      simp [unitAtom, avg, probe, slab, hx]
  unfold divFlux
  change (∫ x in (univ : Set ℝ), avg unitAtom (probe 1 slab 0 ψ x)) = _
  rw [setIntegral_univ, he, integral_indicator measurableSet_Ioc, integral_neg,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hψ.differentiable (by simp) x)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)]
  exact neg_sub _ _

theorem stationary_example : Counterexample := by
  refine ⟨⊤, 1, slab, fun _ _ => unitAtom, zero_lt_one, slab_flux, ?_, ?_, 0, ?_⟩
  · exact fun _ _ => aestronglyMeasurable_const
  · intro p U hU
    have hm : Young ⊤ (fun _ : ℝ => unitAtom) := fun _ => aestronglyMeasurable_const
    refine ⟨fun _ => dual_bound hU slab_flux zero_lt_one p hm, ?_⟩
    intro σ _
    refine ⟨id, strictMono_id, fun ε hε => ⟨0, ?_⟩⟩
    intro i _ j _ ψ
    rw [sub_self, abs_zero]
    exact mul_nonneg hε.le (Real.sqrt_nonneg _)
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let U : Opens ℝ := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  have hu : InteriorDomain U ⊤ :=
    ⟨(isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, subset_univ _⟩
  have hs : tsupport (b : ℝ → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (1 : ℝ) / 2 < 2 by norm_num)
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h1 : b 1 = 0 := b.zero_of_le_dist (show (1 : ℝ) / 2 ≤ dist 1 0 by norm_num)
  have hb : divFlux ⊤ slab 0 (fun _ => unitAtom) b = 1 := by
    rw [slab_eval _ b.contDiff, h0, h1, sub_zero]
  constructor
  · intro hv
    obtain ⟨ε, he, hbnd⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) (hOne (b : ℝ → ℝ))
    obtain ⟨_, hk⟩ := (hv U hu ε he).exists
    have h := hk ⟨b, b.contDiff, b.hasCompactSupport, hs⟩
    change |divFlux ⊤ slab 0 (fun _ => unitAtom) b| ≤ ε * hOne (b : ℝ → ℝ) at h
    rw [hb, abs_one, mul_comm] at h
    exact hbnd.not_ge h
  · rintro ⟨C, a, _, ha, hpow⟩
    have ht : Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-a) * hOne (b : ℝ → ℝ)) atTop
        (𝓝 0) := by
      have hr := (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
      simpa using (hr.const_mul C).mul_const (hOne (b : ℝ → ℝ))
    apply (zero_lt_one : (0 : ℝ) < 1).not_ge
    apply ge_of_tendsto ht
    filter_upwards [hpow] with k hk
    have h := hk ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
    change |divFlux ⊤ slab 0 (fun _ => unitAtom) b| ≤ C * (k : ℝ) ^ (-a) * hOne (b : ℝ → ℝ) at h
    rwa [hb, abs_one] at h

end Example

end

end YoungFlux

open YoungFlux

theorem OMA.solution : type_of% @OMA.S_mo_227870.main := by
  refine ⟨stationary_example, ?_⟩
  intro n _ Ω M hM φ ν ν₀ hφ hm hm₀ hc σ hσ hw p
  apply upgrade (hc p) hσ
  intro U hU ψ
  exact weak_probe (fun r => hm (σ r)) hm₀ hw (probe_int hU hφ hM p ψ)
