import Mathlib

/-!
# Local precompactness of the divergences associated to Young measures

Source: https://mathoverflow.net/questions/227870 (user92360).
Credit: @diegocp01

The first question asks whether precompactness gives convergence to zero or even
a power rate. The second asks for the missing argument for the *difference*
with the weak limit. See E. Yu. Panov, https://www.math.ntnu.no/conservation/2007/009.pdf,
§2 (bounded measure-valued functions and Definition 4) and (34)–(35).

Use representatives on Ω, extended arbitrarily off Ω. A common support bound
lets us take the probability measures on [-M,M]. Continuous tests on that closed
interval extend to the line by clamping. The Carathéodory and local square
envelope conditions are expressed together using the sup norm on continuous
functions on each compact interval. Changing representatives on a null set
does not change the pairings.

We use the equivalent local seminorms on relatively compact open U inside Ω.
The dual norm on H⁻¹(U) can be tested on smooth compactly supported ψ by
density in H¹₀(U). In this complete dual space, precompactness means that every
subsequence has a norm-Cauchy subsequence. We include the dual bound explicitly.
The divergence acts on ψ(x) since the state variable has already been integrated
out. We write a for the positive decay exponent to distinguish it from the
threshold p. The signed measure acts by subtraction of the two pairings.
-/

namespace OMA.S_mo_227870

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions

noncomputable section

abbrev Band (M : ℝ) := ↥(Icc (-M) M)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
variable {M : ℝ}

/-- The two local Carathéodory hypotheses, using the sup norm in the state variable. -/
def Flux (Ω : Opens X) (φ : X → C(ℝ, X)) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ K : Set X, IsCompact K → K ⊆ Ω →
    MemLp (fun x => (φ x).restrict (Icc (-R) R)) 2 (volume.restrict K)

/-- Pairing a probability measure with a continuous state test. -/
def avg (ρ : ProbabilityMeasure (Band M)) (f : C(Band M, ℝ)) : ℝ :=
  ∫ t, f t ∂(ρ : Measure (Band M))

/-- Weak measurability of a probability field with the common support bound. -/
def Young (Ω : Opens X) (ν : X → ProbabilityMeasure (Band M)) : Prop :=
  ∀ f : C(Band M, ℝ), AEStronglyMeasurable (fun x => avg (ν x) f) (volume.restrict Ω)

/-- Weak-* convergence tested against continuous state tests and all L¹ weights. -/
def Weak (Ω : Opens X) (ν : ℕ → X → ProbabilityMeasure (Band M))
    (ν₀ : X → ProbabilityMeasure (Band M)) : Prop :=
  ∀ f : C(Band M, ℝ), ∀ g : X → ℝ, IntegrableOn g Ω →
    Tendsto (fun k => ∫ x in Ω, g x * avg (ν k x) f) atTop
      (𝓝 (∫ x in Ω, g x * avg (ν₀ x) f))

/-- At and below p the difference is zero. This also handles atoms at p. -/
def probe (M : ℝ) (φ : X → C(ℝ, X)) (p : ℝ) (ψ : X → ℝ) (x : X) : C(Band M, ℝ) :=
  ⟨fun t => -(fderiv ℝ ψ x) (φ x (max p (t : ℝ)) - φ x p), by fun_prop⟩

/-- The distributional divergence of the truncated flux, acting on a test function. -/
def divFlux (Ω : Opens X) (φ : X → C(ℝ, X)) (p : ℝ)
    (ν : X → ProbabilityMeasure (Band M)) (ψ : X → ℝ) : ℝ :=
  ∫ x in Ω, avg (ν x) (probe M φ p ψ x)

/-- H¹ norm of a smooth compactly supported test, extended by zero. -/
def hOne (ψ : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, (ψ x) ^ 2 + ‖fderiv ℝ ψ x‖ ^ 2)

def InteriorDomain (U Ω : Opens X) : Prop :=
  IsCompact (closure (U : Set X)) ∧ closure (U : Set X) ⊆ Ω

/-- The dual bound on smooth compactly supported tests. -/
def DualBound (U : Opens X) (T : (X → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : 𝓓(U, ℝ), |T ψ| ≤ C * hOne (ψ : X → ℝ)

/-- Membership and sequential precompactness in each local dual norm. -/
def Precompact (Ω : Opens X) (T : ℕ → (X → ℝ) → ℝ) : Prop :=
  ∀ U : Opens X, InteriorDomain U Ω →
    (∀ k, DualBound U (T k)) ∧ ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ ψ : 𝓓(U, ℝ),
        |T (σ (τ i)) ψ - T (σ (τ j)) ψ| ≤ ε * hOne (ψ : X → ℝ)

/-- Convergence to zero locally in the H⁻¹ norm. -/
def Vanishes (Ω : Opens X) (T : ℕ → (X → ℝ) → ℝ) : Prop :=
  ∀ U : Opens X, InteriorDomain U Ω → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ ψ : 𝓓(U, ℝ), |T k ψ| ≤ ε * hOne (ψ : X → ℝ)

/-- The suggested estimate with a fixed power and constant, for large k. -/
def PowerBound (Ω : Opens X) (T : ℕ → (X → ℝ) → ℝ) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ k in atTop, ∀ ψ : 𝓓(Ω, ℝ),
    |T k ψ| ≤ C * (k : ℝ) ^ (-a) * hOne (ψ : X → ℝ)

/-- A counterexample on the line suffices for the first question. -/
def Counterexample : Prop :=
  ∃ (Ω : Opens ℝ) (M : ℝ) (φ : ℝ → C(ℝ, ℝ)) (ν : ℕ → ℝ → ProbabilityMeasure (Band M)),
    0 < M ∧ Flux Ω φ ∧ (∀ k, Young Ω (ν k)) ∧
    (∀ p, Precompact Ω (fun k => divFlux Ω φ p (ν k))) ∧
    ∃ p, ¬ Vanishes Ω (fun k => divFlux Ω φ p (ν k)) ∧
      ¬ PowerBound Ω (fun k => divFlux Ω φ p (ν k))

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : Counterexample ∧
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Opens (Space n)) (M : ℝ) (_ : 0 < M)
      (φ : Space n → C(ℝ, Space n)) (ν : ℕ → Space n → ProbabilityMeasure (Band M))
      (ν₀ : Space n → ProbabilityMeasure (Band M)),
      Flux Ω φ → (∀ k, Young Ω (ν k)) → Young Ω ν₀ →
      (∀ p, Precompact Ω (fun k => divFlux Ω φ p (ν k))) →
      ∀ σ : ℕ → ℕ, StrictMono σ → Weak Ω (ν ∘ σ) ν₀ →
        ∀ p, Vanishes Ω (fun r ψ => divFlux Ω φ p (ν (σ r)) ψ - divFlux Ω φ p ν₀ ψ) := by
  sorry

end

end OMA.S_mo_227870
