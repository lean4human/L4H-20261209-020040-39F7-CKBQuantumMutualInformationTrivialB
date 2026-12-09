-- trureturing-ref: 63185f022feaf2e0fd83ec4ad53ca657f4ea77f2
import Target
import D5.S3.Quantum.Information.ChenKatoBrandaoCMIRefutation

open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
open D5.S3.Quantum.Information.ChenKatoBrandaoCMIRefutation
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap

-- Adapted from the private witness lemmas underlying the fixed upstream result.
-- The witness retains one bit on a pair of disjoint output supports.

private noncomputable def familyK (n : ℕ) [NeZero n] (p : ℝ) (k : Fin n × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  single (if k.2 then k.1 + 1 else k.1) k.1
    (if k.2 then (Real.sqrt p : ℂ) else (Real.sqrt (1-p) : ℂ))

private theorem family_diag_product (n : ℕ) [NeZero n] (p : ℝ) (hp : p ≤ 1) (j : Fin n) :
    (familyK n p (j,false))ᴴ * familyK n p (j,false) = single j j ((1-p : ℝ) : ℂ) := by
  simp only [familyK, Bool.false_eq_true, ↓reduceIte, conjTranspose_single,
    Complex.star_def, Complex.conj_ofReal, single_mul_single_same]
  congr 1
  exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp)

private theorem family_edge_product (n : ℕ) [NeZero n] (p : ℝ) (j : Fin n) :
    (familyK n p (j+1,false))ᴴ * familyK n p (j,true) =
      single (j+1) j ((Real.sqrt (1-p) * Real.sqrt p : ℝ) : ℂ) := by
  simp [familyK, conjTranspose_single, single_mul_single_same]

private theorem family_normal (n : ℕ) [NeZero n] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ k : Fin n × Bool, (familyK n p k)ᴴ * familyK n p k) = 1 := by
  have htrue (j : Fin n) : (familyK n p (j,true))ᴴ * familyK n p (j,true) =
      single j j (p : ℂ) := by
    simp only [familyK, ↓reduceIte, conjTranspose_single,
      Complex.star_def, Complex.conj_ofReal, single_mul_single_same]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hp0
  ext i j
  simp only [Fintype.sum_prod_type, Matrix.sum_apply, Fintype.sum_bool,
    family_diag_product n p hp1, htrue]
  by_cases hij : i = j
  · subst j
    simp [single, Finset.sum_add_distrib]
  · have hx (x : Fin n) : ¬ (x = i ∧ x = j) := by
      rintro ⟨rfl,h⟩
      exact hij h
    simp [single, Matrix.one_apply, hij, hx]

private theorem family_correctable (n : ℕ) [NeZero n] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    correctable (familyK n p) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Algebra.adjoin_le
  intro O hO
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcoef : ((1-p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr hp1))
  have hecoef : ((Real.sqrt (1-p) * Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (mul_pos (Real.sqrt_pos.2 (sub_pos.mpr hp1)) (Real.sqrt_pos.2 hp0)))
  have hoff (i j : Fin n) (hij : i ≠ j) : O i j = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
      (hO (j,false) (j,false)).eq
    rw [family_diag_product n p hp1.le j] at h
    have hh : O i j * ((1-p : ℝ) : ℂ) = 0 := by
      simpa [Matrix.mul_apply, Matrix.single, hij, eq_comm] using h
    exact (mul_eq_zero.mp hh).resolve_right hcoef
  have hedge (j : Fin n) : O (j+1) (j+1) = O j j := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (j+1) j)
      (hO (j+1,false) (j,true)).eq
    rw [family_edge_product] at h
    have hh : O (j+1) (j+1) * ((Real.sqrt (1-p) * Real.sqrt p : ℝ) : ℂ) =
        ((Real.sqrt (1-p) * Real.sqrt p : ℝ) : ℂ) * O j j := by
      simpa [Matrix.mul_apply, Matrix.single, eq_comm] using h
    rw [mul_comm _ (O j j)] at hh
    exact mul_right_cancel₀ hecoef hh
  have hdiag (k : ℕ) : ∀ hk : k < n, O ⟨k,hk⟩ ⟨k,hk⟩ = O 0 0 := by
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hs : (⟨k,hk'⟩ : Fin n) + 1 = ⟨k+1,hk⟩ := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hk]
      rw [← hs, hedge, ih hk']
  change O ∈ (⊥ : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
  rw [Algebra.mem_bot]
  refine ⟨O 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Algebra.algebraMap_eq_smul_one] using (hdiag i.val i.isLt).symm
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij, hoff i j hij]

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem assoc_diagonal (r : (A × B) × C → ℝ) :
    (diagonal (fun x => (r x : ℂ))).submatrix
      (fun x : A × (B × C) => ((x.1,x.2.1),x.2.2))
      (fun x : A × (B × C) => ((x.1,x.2.1),x.2.2)) =
    diagonal (fun x : A × (B × C) => (r ((x.1,x.2.1),x.2.2) : ℂ)) := by
  ext i j
  simp [Matrix.diagonal, Matrix.submatrix_apply, Prod.ext_iff, and_assoc]

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem cmi_diagonal (r : (A × B) × C → ℝ) :
    cmi (diagonal (fun x => (r x : ℂ))) =
      (∑ ab : A × B, Real.negMulLog (∑ c, r (ab,c))) +
      (∑ bc : B × C, Real.negMulLog (∑ a, r ((a,bc.1),bc.2))) -
      (∑ b : B, Real.negMulLog (∑ c, ∑ a, r ((a,b),c))) -
      ∑ x, Real.negMulLog (r x) := by
  unfold cmi
  rw [partialTraceRight_diagonal, assoc_diagonal, partialTraceLeft_diagonal,
    partialTraceRight_diagonal]
  simp only [entropy_diagonal]


private noncomputable def witnessWeights (x : (Fin 2 × Fin 1) × Fin 4) : ℝ :=
  if (x.1.1 = 0 ∧ x.2 = 0) ∨ (x.1.1 = 1 ∧ x.2 = 2) then 1/2 else 0

private noncomputable def witnessMatrix : Matrix ((Fin 2 × Fin 1) × Fin 4) ((Fin 2 × Fin 1) × Fin 4) ℂ :=
  diagonal (fun x => (witnessWeights x : ℂ))

private noncomputable def outputWeights (x : (Fin 2 × Fin 1) × Fin 4) : ℝ :=
  if (x.1.1 = 0 ∧ (x.2 = 0 ∨ x.2 = 1)) ∨
     (x.1.1 = 1 ∧ (x.2 = 2 ∨ x.2 = 3)) then 1/4 else 0

private noncomputable def outputMatrix : Matrix ((Fin 2 × Fin 1) × Fin 4) ((Fin 2 × Fin 1) × Fin 4) ℂ :=
  diagonal (fun x => (outputWeights x : ℂ))

private theorem witness_cmi : cmi witnessMatrix = Real.log 2 := by
  rw [witnessMatrix, cmi_diagonal]
  simp [witnessWeights, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [Real.negMulLog, Real.log_div, Real.log_inv, Real.log_pow]
  ring

private theorem output_cmi : cmi outputMatrix = Real.log 2 := by
  rw [outputMatrix, cmi_diagonal]
  simp [outputWeights, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [Real.negMulLog, Real.log_div, Real.log_inv, Real.log_pow]
  ring

private theorem witness_density : witnessMatrix.PosSemidef ∧ witnessMatrix.trace = 1 := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro x
    change (0 : ℂ) ≤ (witnessWeights x : ℂ)
    have hx : 0 ≤ witnessWeights x := by
      unfold witnessWeights
      split <;> norm_num
    exact_mod_cast hx
  · simp [witnessMatrix, Matrix.trace_diagonal, witnessWeights,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num

private noncomputable def witnessState : DensityState ((Fin 2 × Fin 1) × Fin 4) :=
  ⟨CStarMatrix.ofMatrix witnessMatrix,
    map_nonneg CStarMatrix.ofMatrixStarAlgEquiv witness_density.1.nonneg,
    witness_density.2⟩

private theorem witness_entry
    (L : Matrix ((Fin 2 × Fin 1) × Fin 4) ((Fin 2 × Fin 1) × Fin 4) ℂ)
    (i j : (Fin 2 × Fin 1) × Fin 4) :
    (L * witnessMatrix * Lᴴ) i j =
      L i ((0, 0), 0) * (1 / 2 : ℂ) * star (L j ((0, 0), 0)) +
      L i ((1, 0), 2) * (1 / 2 : ℂ) * star (L j ((1, 0), 2)) := by
  rw [Matrix.mul_apply]
  simp [witnessMatrix, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_succ, witnessWeights]

private theorem witness_action : (of_kraus
    (fun i => (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ familyK 4 (1 / 2) i)
    (fun i => (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ familyK 4 (1 / 2) i))
    witnessMatrix = outputMatrix := by
  change (∑ i : Fin 4 × Bool,
    ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ familyK 4 (1 / 2) i) *
      witnessMatrix *
    ((1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ familyK 4 (1 / 2) i)ᴴ) = outputMatrix
  have hsq2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  simp only [Matrix.sum_apply, witness_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
    simp [familyK, outputMatrix, outputWeights, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal, Matrix.single, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [hsq2]

private theorem output_as_sum {ι a b : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [DecidableEq a] (L : ι → Matrix b a ℂ) (M : Matrix a a ℂ) :
    of_kraus L L M = ∑ i, L i * M * (L i)ᴴ := by
  simp only [of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem mutualInfo_eq_cmi (a c : ℕ)
    (M : Matrix ((Fin a × Fin 1) × Fin c) ((Fin a × Fin 1) × Fin c) ℂ) :
    CKBMutualInformation.mutualInfo a c M = cmi M := rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨η, hη, hbound⟩ := h 4 4 (Fin 4 × Bool) (familyK 4 (1 / 2))
    (family_normal 4 (1 / 2) (by norm_num) (by norm_num))
    (family_correctable 4 (1 / 2) (by norm_num) (by norm_num))
  have hb := hbound 2 witnessState
  let L := fun i =>
    (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) ⊗ₖ familyK 4 (1 / 2) i
  change CKBMutualInformation.mutualInfo 2 4 (∑ i, L i * witnessMatrix * (L i)ᴴ) ≤
    η * CKBMutualInformation.mutualInfo 2 4 witnessMatrix at hb
  rw [mutualInfo_eq_cmi, mutualInfo_eq_cmi, ← output_as_sum L, witness_action,
    witness_cmi, output_cmi] at hb
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith
