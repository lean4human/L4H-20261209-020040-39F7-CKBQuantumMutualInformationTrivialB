import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

/-- Positive semidefinite trace-one matrices, including singular states. -/
def CKBMutualInformation.DensityState (n : Type*) [Fintype n] [DecidableEq n] :=
  {ρ : CStarMatrix n n ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

/-- The scalar-algebra test uses the full input-space Kraus commutant. -/
def CKBMutualInformation.correctable {ι a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (K : ι → Matrix b a ℂ) : Subalgebra ℂ (Matrix a a ℂ) :=
  Algebra.adjoin ℂ {O | ∀ i j, Commute O ((K i)ᴴ * K j)}

noncomputable def CKBMutualInformation.entropy {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then ∑ i, Real.negMulLog (h.eigenvalues i) else 0

/-- Mutual information in nats, encoded as the source's CMI with a one-dimensional B. -/
noncomputable def CKBMutualInformation.mutualInfo (a c : ℕ)
    (M : Matrix ((Fin a × Fin 1) × Fin c) ((Fin a × Fin 1) × Fin c) ℂ) : ℝ :=
  let ρAB : Matrix (Fin a × Fin 1) (Fin a × Fin 1) ℂ :=
    fun i j => ∑ k : Fin c, M (i, k) (j, k)
  let ρBC : Matrix (Fin 1 × Fin c) (Fin 1 × Fin c) ℂ :=
    fun i j => ∑ k : Fin a, M ((k, i.1), i.2) ((k, j.1), j.2)
  let ρB : Matrix (Fin 1) (Fin 1) ℂ :=
    fun i j => ∑ k : Fin c, ρBC (i, k) (j, k)
  entropy ρAB + entropy ρBC - entropy ρB - entropy M

/-- The question following Proposition III.4, with a channel-dependent uniform factor. -/
def wishpool_target_prop : Prop :=
  ∀ (n n' : ℕ) (ι : Type) [Fintype ι] (K : ι → Matrix (Fin n') (Fin n) ℂ),
    (∑ i, (K i)ᴴ * K i) = 1 →
    CKBMutualInformation.correctable K = ⊥ →
    ∃ η : ℝ, η < 1 ∧
      ∀ (a : ℕ) (ρ : CKBMutualInformation.DensityState ((Fin a × Fin 1) × Fin n)),
        let L := fun i => (1 : Matrix (Fin a × Fin 1) (Fin a × Fin 1) ℂ) ⊗ₖ K i
        let M := CStarMatrix.ofMatrix.symm ρ.val
        CKBMutualInformation.mutualInfo a n' (∑ i, L i * M * (L i)ᴴ) ≤
          η * CKBMutualInformation.mutualInfo a n M
