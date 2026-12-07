import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Decaying Robin problems outside the unit ball

Source: https://mathoverflow.net/questions/401674
The boundary trace is extended along rays. The derivative at radius one is the
one-sided derivative toward increasing radius. Functions on the closed exterior
are represented by ambient functions; uniqueness is equality on the exterior.
-/

namespace OMA.S_mo_401674

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

def exterior : Set E := {x | 1 ≤ ‖x‖}

def boundary : Set E := Metric.sphere 0 1

/-- The classical exterior problem with angular forcing and fixed Robin data. -/
def Solves (u f h : E → ℝ) : Prop :=
  ContinuousOn u exterior ∧
  (∀ x, 1 < ‖x‖ → ContDiffAt ℝ 2 u x) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : E, R < ‖x‖ → |u x| < ε) ∧
  (∀ x : E, 1 < ‖x‖ →
    -Laplacian.laplacian u x + u x / ‖x‖ ^ 2 = f (‖x‖⁻¹ • x)) ∧
  (∀ w ∈ boundary, HasDerivWithinAt (fun r : ℝ => u (r • w))
    (h w - 5 * u w) (Set.Ici 1) 1)

/-- Uniqueness concerns only the domain where the source poses the problem. -/
def UniqueSolution (u f h : E → ℝ) : Prop :=
  Solves u f h ∧ ∀ v, Solves v f h → Set.EqOn v u exterior

/-- Weighted Hölder convergence with exponent one (the Lipschitz norm).
The weight is 1 + |x|. Both the supremum norm and Lipschitz seminorm of
the weighted error tend to zero on the entire exterior domain. -/
def WeightedHolderConverges (u : ℕ → E → ℝ) (v : E → ℝ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop,
    (∀ x ∈ exterior, |(1 + ‖x‖) * (u n x - v x)| ≤ (ε : ℝ)) ∧
    LipschitzOnWith ε (fun x => (1 + ‖x‖) * (u n x - v x)) exterior

/-- All three proposed conclusions hold for a sequence of the stated solutions. -/
theorem main : ∀ (h : E → ℝ), ContDiffOn ℝ ⊤ h boundary →
    ∀ (u : ℕ → E → ℝ) (C : ℝ),
    IsLUB ((fun x => |u 0 x|) '' exterior) C →
    UniqueSolution (u 0) (fun _ => 0) h →
    UniqueSolution (u 1) (fun w => u 0 w - C) h →
    (∀ n : ℕ, UniqueSolution (u (n + 2)) (u (n + 1)) h) →
    (∃ K : ℝ≥0, ∀ n, eLpNorm (u n) 2 ((μH[2]).restrict boundary) ≤ (K : ℝ≥0∞)) ∧
    (∃ b : ℝ, ∀ n x, x ∈ exterior → b ≤ u n x) ∧
    (∃ v : E → ℝ, WeightedHolderConverges u v) := by
  sorry

end OMA.S_mo_401674
