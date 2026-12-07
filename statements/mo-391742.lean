import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Equations of bounded degree defining the locus of matrices of corank at least two

Source: https://mathoverflow.net/questions/391742

The common zero set is taken over the complex numbers.  The original problem
asks for an elementary proof of the inequality when the defining equations have
total degree at most the order of the submaximal minors.
-/

namespace OMA.S_mo_391742

/-- At least twice the matrix size many submaximal-degree equations are needed. -/
theorem main : ∀ (p m : ℕ), 2 ≤ p →
    ∀ g : Fin m → MvPolynomial (Fin p × Fin p) ℂ,
      (∀ i, (g i).totalDegree ≤ p - 1) →
      (∀ A : Matrix (Fin p) (Fin p) ℂ,
        (∀ i, MvPolynomial.eval (fun ij : Fin p × Fin p => A ij.1 ij.2) (g i) = 0) ↔
          A.rank ≤ p - 2) →
      2 * p ≤ m := by
  sorry

end OMA.S_mo_391742
