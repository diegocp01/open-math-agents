import Mathlib

/-!
# Discrete logarithms and primitive elements in finite fields

Source: https://mathoverflow.net/questions/420581 (aleph)
Credit: @diegocp01

We interpret "a modification" as a black-box reduction. The two inputs from
the literature are Shoup's short candidate list containing a generator and
a discrete log routine with expected time at most T on generator bases.
The routine need not even halt on other bases. There is no factorization input.

Run a copy for each candidate base and each target in g :: S, in lockstep.
At round t the table gives the current natural-number guesses (use zero
until an answer is available). A completed valid answer persists. Use
canonical residues below N = #K - 1, so verification uses short exponents.
An accepted row gives both a generator and the least positive exponent
taking g to one. Comparing that exponent to N tests primitivity.

The time statement bounds rounds by a measurable random variable, not
supplied to the algorithm. With m candidates each round advances m(m+1)
copies by one step and uses at most m(m+1) power checks and one gcd.
Thus the bound (m+1)T preserves expected quasi-polynomial time for the
polynomial-size lists of Shoup in small characteristic. The result applies
to arbitrary finite fields and does not assume independent runtimes.
-/

namespace OMA.S_mo_420581

open MeasureTheory
open scoped ENNReal

variable {K : Type} [Field K] [DecidableEq K]

def passes (N : ℕ) (targets : List Kˣ) (D : Kˣ → Kˣ → ℕ) (a : Kˣ) : Bool :=
  targets.all fun x => decide (D a x < N) && decide (a ^ D a x = x)

def scan (N : ℕ) (S : List Kˣ) (g : Kˣ) (D : Kˣ → Kˣ → ℕ) : Option (Kˣ × ℕ) :=
  (S.find? (passes N (g :: S) D)).map fun a => (a, N / Nat.gcd N (D a g))

theorem main :
    ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K]
      (N : ℕ), N = Fintype.card K - 1 →
    ∀ (S : List Kˣ), (∃ b ∈ S, orderOf b = N) →
    ∀ (g : Kˣ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : Ω → ℕ → Kˣ → Kˣ → ℕ) (τ : Kˣ → Kˣ → Ω → ℕ) (T : ℝ≥0∞), T ≠ ∞ →
    (∀ b ∈ S, orderOf b = N → ∀ x ∈ g :: S,
      Measurable (fun ω => (τ b x ω : ℝ≥0∞)) ∧
      (∫⁻ ω, (τ b x ω : ℝ≥0∞) ∂μ) ≤ T ∧
      (∀ᵐ ω ∂μ, 0 < τ b x ω ∧ ∀ t ≥ τ b x ω, D ω t b x < N ∧ b ^ D ω t b x = x)) →
    (∀ ω t a k, scan N S g (D ω t) = some (a, k) →
      orderOf a = N ∧ IsLeast {d : ℕ | 0 < d ∧ g ^ d = 1} k ∧
      (k = N ↔ orderOf g = N)) ∧
    ∃ B : Ω → ℕ, Measurable (fun ω => (B ω : ℝ≥0∞)) ∧
      (∫⁻ ω, (B ω : ℝ≥0∞) ∂μ) ≤ ↑(S.length + 1) * T ∧
      (∀ᵐ ω ∂μ, 0 < B ω ∧ ∀ t ≥ B ω, (scan N S g (D ω t)).isSome = true) := by
  sorry

end OMA.S_mo_420581
