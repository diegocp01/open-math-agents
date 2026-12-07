import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# A fixed lower-weight recurrence for Kostka–Foulkes polynomials

Source: https://mathoverflow.net/questions/489191/linear-recurrence-for-kostka-foulkes-polynomials

The upper weight varies over a fixed root-lattice coset. The finite shifts and
polynomial coefficients are uniform in the lower weight. The exceptional set of
initial values may depend on that weight. All weights outside the dominant
chamber are extended by zero.
-/

namespace OMA.S_mo_489191

open scoped BigOperators
open Classical

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- Positive roots with respect to the specified simple roots. -/
noncomputable def positive (P : RootPairing ι ℚ M N) (b : P.Base) : Finset ι := by
  classical exact Finset.univ.filter b.IsPos

/-- Half the sum of the positive roots. -/
noncomputable def rho (P : RootPairing ι ℚ M N) (b : P.Base) : M :=
  (1 / 2 : ℚ) • ∑ i ∈ positive P b, P.root i

/-- Kostant's q-partition polynomial. Only finitely many root decompositions
of a given vector exist because all positive roots have positive height. -/
noncomputable def qPartition (P : RootPairing ι ℚ M N) (b : P.Base) (v : M) : Polynomial ℤ := by
  classical
  exact ∑ᶠ u : (positive P b → ℕ),
    if (∑ i : positive P b, u i • P.root i.val) = v then
      Polynomial.X ^ (∑ i : positive P b, u i) else 0

/-- A weight is dominant integral if each simple coroot takes a natural value. -/
def dominantIntegral (P : RootPairing ι ℚ M N) (b : P.Base) (v : M) : Prop :=
  ∀ i ∈ b.support, ∃ z : ℕ, P.coroot' i v = (z : ℚ)

/-- The positive-root lattice shift represented by its simple-root coordinates. -/
noncomputable def shift (P : RootPairing ι ℚ M N) (b : P.Base) (k : b.support → ℕ) : M :=
  ∑ i : b.support, k i • P.root i.val

/-- Lusztig's alternating formula. The length parity is given by the number
of positive roots that the Weyl element sends to negative roots. -/
noncomputable def kostka (P : RootPairing ι ℚ M N) (b : P.Base) [Fintype P.weylGroup]
    (lam mu : M) : Polynomial ℤ := by
  classical
  exact if dominantIntegral P b lam then
    ∑ w : P.weylGroup,
      (-1 : Polynomial ℤ) ^ ((positive P b).filter
        (fun i => ¬ b.IsPos (w.val.toHom.indexEquiv i))).card *
      qPartition P b (w • (lam + rho P b) - (mu + rho P b))
    else 0

/-- A finite constant-coefficient recurrence in the upper dominant weight,
for each fixed lower dominant weight of a finite reduced crystallographic root
system. Nonzero nonnegative shifts force every contributing upper weight to be
strictly lower in the dominance order. The recurrence holds off a finite set
of base values. Its shift set and coefficients depend only on the root system. -/
theorem main : ∀ (P : RootPairing ι ℚ M N) (b : P.Base) [P.IsReduced] [P.IsCrystallographic]
    [Fintype P.weylGroup],
    ∃ (shifts : Finset (b.support → ℕ)) (c : (b.support → ℕ) → Polynomial ℤ),
      0 ∉ shifts ∧ ∀ mu : M, dominantIntegral P b mu →
      ∃ seeds : Finset (b.support → ℕ), ∀ k : b.support → ℕ, k ∉ seeds →
      kostka P b (mu + shift P b k) mu =
        ∑ d ∈ shifts, if d ≤ k then c d * kostka P b (mu + shift P b (k - d)) mu else 0 := by
  sorry

end OMA.S_mo_489191
