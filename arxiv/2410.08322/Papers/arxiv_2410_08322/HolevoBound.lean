module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Papers.arxiv_2410_08322.QuantumDefs
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Relative Entropy Monotonicity, Holevo's Bound, and Quantum Pinsker's Inequality

Quantum information-theoretic foundations for *Extendibility of fermionic states and rigorous
ground state approximations of interacting fermionic systems* (`arXiv:2410.08322v1`), proved under
standard Lean axioms:

1. Uhlmann monotonicity of quantum relative entropy under partial trace (via Weyl–Heisenberg
   twirling and Lieb's joint convexity).
2. Finite POVMs (`Matrix.IsPOVM`), unitary Naimark dilation, measurement monotonicity of relative
   entropy, and Holevo's bound (`holevo_bound_ensemble`, `holevo_quantity_le_log_card`).
3. Quantum Pinsker's inequality (`schattenNorm_one_sub_sq_div_two_le_relativeEntropy`,
   `schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy`) and the quantum-classical ensemble
   Pinsker inequality (`sum_schattenNorm_one_sub_avg_le_sqrt_two_mul_holevo`) for arbitrary density
   matrices without positive-definiteness assumptions.
-/

@[expose] public section
noncomputable section

open scoped Matrix Kronecker InnerProductSpace ComplexOrder MatrixOrder BigOperators
open Filter Topology

namespace Papers.arxiv_2410_08322

/-! ### 1. Uhlmann Monotonicity of Quantum Relative Entropy under Partial Trace -/

section UhlmannAndHolevo

private def reRelEnt {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  Complex.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace

private lemma sum_rootOfUnity_mul {k : ℕ} [NeZero k] (a : ZMod k) :
    ∑ v : ZMod k, WeylHeisenberg.rootOfUnity (v * a) = if a = 0 then (k : ℂ) else 0 := by
  have htr := Matrix.trace_weylHeisenberg (0 : ZMod k) a
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.weylHeisenberg_apply, add_zero, ↓reduceIte,
    true_and] at htr
  rw [← htr]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

private lemma unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr h)

private lemma posDef_conj_unitary {m n : Type*} [Finite m] [DecidableEq m] [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {W : Matrix m n ℂ} (hW' : W * Wᴴ = 1) :
    (W * A * Wᴴ).PosDef := by
  have := Fintype.ofFinite m
  exact hA.mul_mul_conjTranspose_same fun _ _ hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hW'] using congrArg (· ᵥ* Wᴴ) hxy

private lemma posDef_partialTraceRight {m n : Type*} [Finite m] [Fintype n] [Nonempty n]
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.PosDef) : X.partialTraceRight.PosDef := by
  classical
  have := Fintype.ofFinite m
  have hH : X.partialTraceRight.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.partialTraceRight_conjTranspose, hX.isHermitian.eq]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun v hv ↦ ?_⟩
  have h1 : star v ⬝ᵥ X.partialTraceRight *ᵥ v =
      ∑ r : n, star (fun p : m × n ↦ if p.2 = r then v p.1 else 0) ⬝ᵥ
        X *ᵥ (fun p : m × n ↦ if p.2 = r then v p.1 else 0) := by
    symm
    have hterm (r : n) :
        star (fun p : m × n ↦ if p.2 = r then v p.1 else 0) ⬝ᵥ
          X *ᵥ (fun p : m × n ↦ if p.2 = r then v p.1 else 0) =
        ∑ i : m, star (v i) * ∑ j : m, X (i, r) (j, r) * v j := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single r] <;> simp (config := { contextual := true })
      · intro r' _ hr'; simp [hr']
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Matrix.partialTraceRight_apply, Finset.mul_sum,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
  rw [h1]
  exact Finset.sum_pos (fun r _ ↦ (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 fun h0 ↦
    hv (funext fun i ↦ by simpa using congrFun h0 (i, r))) Finset.univ_nonempty

private lemma reRelEnt_conj_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) (ρ σ : Matrix n n ℂ) :
    reRelEnt (W * ρ * Wᴴ) (W * σ * Wᴴ) = reRelEnt ρ σ := by
  rw [reRelEnt, reRelEnt,
    Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero ρ,
    Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero σ,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hassoc : (W * ρ * Wᴴ) * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ) =
      W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
    calc _ = W * ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_conj_of_conjTranspose_mul_self hW]

private lemma reRelEnt_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (ρ σ : Matrix n n ℂ) :
    reRelEnt (ρ.submatrix e e) (σ.submatrix e e) = reRelEnt ρ σ := by
  let W : Matrix m n ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, W]
    rw [Finset.sum_eq_single (e.symm j₁)]
    · by_cases h : j₁ = j₂ <;> simp [h]
    · intro i _ hi; simp [show e i ≠ j₁ from fun h ↦ hi ((e.symm_apply_eq).mpr h.symm).symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hconj (A : Matrix n n ℂ) : W * A * Wᴴ = A.submatrix e e := by
    ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.submatrix_apply, W]
    rw [Finset.sum_eq_single (e i₂)]
    · rw [Finset.sum_eq_single (e i₁)] <;> simp (config := { contextual := true }) [eq_comm]
    · intro _ _ hk; simp [Ne.symm hk]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [← hconj ρ, ← hconj σ, reRelEnt_conj_unitary hW]

private lemma reRelEnt_avg_unitary_le {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [Nonempty ι] {ρ σ : Matrix α α ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (U : ι → Matrix α α ℂ) (hUl : ∀ i, (U i)ᴴ * U i = 1) (hUr : ∀ i, U i * (U i)ᴴ = 1) :
    reRelEnt ((Fintype.card ι : ℝ)⁻¹ • ∑ i, U i * ρ * (U i)ᴴ)
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i, U i * σ * (U i)ᴴ) ≤ reRelEnt ρ σ := by
  have hc0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconv := (Matrix.convexOn_re_relativeEntropy_posDef (n := α) (𝕜 := ℂ)).map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
    (p := fun i ↦ (U i * ρ * (U i)ᴴ, U i * σ * (U i)ᴴ))
    (fun _ _ ↦ by positivity) (by simp [hc0])
    (fun i _ ↦ ⟨posDef_conj_unitary hρ (hUr i), posDef_conj_unitary hσ (hUr i)⟩)
  rw [show ∑ i : ι, ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (U i * ρ * (U i)ᴴ, U i * σ * (U i)ᴴ) =
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i, U i * ρ * (U i)ᴴ,
        (Fintype.card ι : ℝ)⁻¹ • ∑ i, U i * σ * (U i)ᴴ) from
    Prod.ext (by simp [Prod.fst_sum, Finset.smul_sum])
      (by simp [Prod.snd_sum, Finset.smul_sum])] at hconv
  have hR : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * reRelEnt (U i * ρ * (U i)ᴴ) (U i * σ * (U i)ᴴ) =
      reRelEnt ρ σ := by
    simp_rw [reRelEnt_conj_unitary (hUl _), ← Finset.sum_mul]; simp [hc0]
  exact hR ▸ hconv

private lemma sum_weylHeisenberg_conj {k : ℕ} [NeZero k] (B : Matrix (ZMod k) (ZMod k) ℂ) :
    ∑ u : ZMod k, ∑ v : ZMod k,
        Matrix.weylHeisenberg u v * B * (Matrix.weylHeisenberg u v)ᴴ =
      (k : ℂ) • B.trace • (1 : Matrix (ZMod k) (ZMod k) ℂ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (u v : ZMod k) :
      (Matrix.weylHeisenberg u v * B * (Matrix.weylHeisenberg u v)ᴴ) i j =
        B (i - u) (j - u) * WeylHeisenberg.rootOfUnity (v * (i - j)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.weylHeisenberg_apply]
    rw [Finset.sum_eq_single (j - u)]
    · rw [Finset.sum_eq_single (i - u)]
      · simp only [sub_add_cancel, ↓reduceIte, WeylHeisenberg.rootOfUnity_star]
        rw [mul_comm (WeylHeisenberg.rootOfUnity _), mul_assoc, ← WeylHeisenberg.rootOfUnity_add]
        congr 2; ring
      · intro x _ hx; simp [show i ≠ x + u from fun h ↦ hx (by linear_combination -h)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro y _ hy; simp [show j ≠ y + u from fun h ↦ hy (by linear_combination -h)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul, sub_eq_zero]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]; rw [← Finset.sum_mul, mul_comm]; congr 1
    exact Fintype.sum_equiv (Equiv.subLeft i) _ (fun x ↦ B x x) fun _ ↦ rfl
  · simp [hij]

private lemma reRelEnt_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A B : Matrix m m ℂ} {τ : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hτ : τ.PosDef) (hτ_tr : τ.trace = 1) :
    reRelEnt (A ⊗ₖ τ) (B ⊗ₖ τ) = reRelEnt A B := by
  have hsub : cfc Real.log A ⊗ₖ (1 : Matrix n n ℂ) - cfc Real.log B ⊗ₖ (1 : Matrix n n ℂ) =
      (cfc Real.log A - cfc Real.log B) ⊗ₖ (1 : Matrix n n ℂ) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]
  rw [reRelEnt, reRelEnt, hA.cfc_log_kronecker hτ, hB.cfc_log_kronecker hτ,
    add_sub_add_right_eq_sub, hsub, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.trace_kronecker, hτ_tr, mul_one]

private lemma reRelEnt_partialTraceRight_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    reRelEnt ρ.partialTraceRight σ.partialTraceRight ≤ reRelEnt ρ σ := by
  by_cases hn : IsEmpty n
  · have h0 (X : Matrix (m × n) (m × n) ℂ) : X.partialTraceRight = 0 := by
      ext; simp [Matrix.partialTraceRight_apply]
    simp [reRelEnt, h0, Matrix.trace]
  have : Nonempty n := not_isEmpty_iff.mp hn
  set k := Fintype.card n; have : NeZero k := ⟨Fintype.card_ne_zero⟩
  let e : ZMod k ≃ n := Fintype.equivOfCardEq (ZMod.card k)
  let ep : m × ZMod k ≃ m × n := Equiv.prodCongr (Equiv.refl m) e
  have hpt (X : Matrix (m × n) (m × n) ℂ) : (X.submatrix ep ep).partialTraceRight =
      X.partialTraceRight := by
    ext i j
    simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, ep, Equiv.prodCongr_apply]
    exact Equiv.sum_comp e fun r ↦ X (i, r) (j, r)
  let U : ZMod k × ZMod k → Matrix (m × ZMod k) (m × ZMod k) ℂ :=
    fun uv ↦ (1 : Matrix m m ℂ) ⊗ₖ Matrix.weylHeisenberg uv.1 uv.2
  have hUl (uv) : (U uv)ᴴ * U uv = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hUr (uv) : U uv * (U uv)ᴴ = 1 := by
    simp [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  let τ : Matrix (ZMod k) (ZMod k) ℂ := (k : ℝ)⁻¹ • (1 : Matrix (ZMod k) (ZMod k) ℂ)
  have htwirl (X : Matrix (m × ZMod k) (m × ZMod k) ℂ) :
      (Fintype.card (ZMod k × ZMod k) : ℝ)⁻¹ • ∑ uv, U uv * X * (U uv)ᴴ =
        X.partialTraceRight ⊗ₖ τ := by
    ext ⟨a, i⟩ ⟨b, j⟩; rw [Matrix.smul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    let B : Matrix (ZMod k) (ZMod k) ℂ := Matrix.of fun x y ↦ X (a, x) (b, y)
    have hblk (u v : ZMod k) : (U (u, v) * X * (U (u, v))ᴴ) (a, i) (b, j) =
        (Matrix.weylHeisenberg u v * B * (Matrix.weylHeisenberg u v)ᴴ) i j := by
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, B]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [eq_comm]
      · intro _ _ hb'; simp [Ne.symm hb']
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    simp_rw [hblk, ← Matrix.sum_apply, sum_weylHeisenberg_conj]
    have htr : B.trace = X.partialTraceRight a b := by
      simp [Matrix.trace, Matrix.partialTraceRight_apply, B]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    simp only [Fintype.card_prod, ZMod.card, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul, smul_eq_mul, htr, τ]
    push_cast; by_cases hij : i = j
    · simp [hij]; field_simp [hk0]
    · simp [hij]
  have hτ_pd : τ.PosDef := by
    simpa [τ, ZMod.card] using (Matrix.posDef_inv_card_smul_one (m := ZMod k) (𝕜 := ℂ))
  have hτ_tr : τ.trace = 1 := by
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    simp [τ, Matrix.trace_smul, Matrix.trace_one, ZMod.card, Complex.real_smul, hk0]
  have havg := reRelEnt_avg_unitary_le (hρ.submatrix ep.injective) (hσ.submatrix ep.injective)
    U hUl hUr
  rw [htwirl (ρ.submatrix ep ep), htwirl (σ.submatrix ep ep),
    reRelEnt_kronecker_right (posDef_partialTraceRight (hρ.submatrix ep.injective))
      (posDef_partialTraceRight (hσ.submatrix ep.injective)) hτ_pd hτ_tr,
    hpt ρ, hpt σ, reRelEnt_submatrix_equiv ep ρ σ] at havg
  exact havg

/-- **Uhlmann monotonicity of quantum relative entropy under partial trace** for positive definite
matrices: `D(Tr_B ρ ‖ Tr_B σ) ≤ D(ρ ‖ σ)`. -/
theorem relativeEntropy_partialTraceRight_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Matrix.relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤
      Matrix.relativeEntropy ρ σ := by
  by_cases hn : IsEmpty n
  · have hpt0 : ∀ X : Matrix (m × n) (m × n) ℂ, X.partialTraceRight = 0 := fun X ↦ by
      ext; simp [Matrix.partialTraceRight_apply]
    rw [hpt0 ρ, hpt0 σ, Matrix.relativeEntropy_self, Matrix.relativeEntropy_of_posDef hσ]
    simp [Matrix.trace]
  have : Nonempty n := not_isEmpty_iff.mp hn
  rw [Matrix.relativeEntropy_of_posDef (posDef_partialTraceRight hσ),
    Matrix.relativeEntropy_of_posDef hσ]
  exact EReal.coe_le_coe_iff.mpr (reRelEnt_partialTraceRight_le hρ hσ)

/-! ### 2. POVMs, Measurement Monotonicity, and Holevo's Bound -/

private lemma cfc_diagonal_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (a i : ℂ)) = Matrix.diagonal fun i ↦ (f (a i) : ℂ) := by
  let D : Matrix α α ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  have hD : D.IsHermitian := by ext i j; by_cases h : i = j <;> simp [D, h, eq_comm]
  ext i j
  let W : Matrix α Unit ℂ := Matrix.of fun k _ ↦ if k = j then 1 else 0
  let B : Matrix Unit Unit ℂ := (a j) • (1 : Matrix Unit Unit ℂ)
  have hB : B.IsHermitian := by ext ⟨⟩ ⟨⟩; simp [B, Complex.real_smul]
  have hmul : D * W = W * B := by
    ext k ⟨⟩; by_cases hk : k = j <;>
      simp [D, W, B, Matrix.mul_apply, Matrix.diagonal_apply, Complex.real_smul, hk]
  have hcfc := congrFun (congrFun (hD.cfc_mul_eq_mul_cfc hB hmul f) i) ()
  have hBcfc : cfc f B = (f (a j)) • (1 : Matrix Unit Unit ℂ) := by
    simp only [B, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap]
  rw [hBcfc] at hcfc
  by_cases hij : i = j
  · subst hij; simpa [W, Matrix.mul_apply, Complex.real_smul] using hcfc
  · simpa [W, Matrix.mul_apply, Complex.real_smul, hij] using hcfc

private lemma reRelEnt_diagonal_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A B : Matrix α α ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    reRelEnt (Matrix.diagonal A.diag) (Matrix.diagonal B.diag) ≤ reRelEnt A B := by
  set k := Fintype.card α; have : NeZero k := ⟨Fintype.card_ne_zero⟩
  let e : α ≃ ZMod k := Fintype.equivOfCardEq (ZMod.card k).symm
  let P : ZMod k → Matrix α α ℂ := fun v ↦
    Matrix.diagonal fun a ↦ WeylHeisenberg.rootOfUnity (v * e a)
  have hPl (v : ZMod k) : (P v)ᴴ * P v = 1 := by
    ext i j; simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add]; simp
      · simp [hij]
    · intro _ _ hr; simp [hr]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hpinch (M : Matrix α α ℂ) :
      (Fintype.card (ZMod k) : ℝ)⁻¹ • ∑ v : ZMod k, P v * M * (P v)ᴴ = Matrix.diagonal M.diag := by
    ext i j; rw [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
    have hterm (v : ZMod k) : (P v * M * (P v)ᴴ) i j =
        M i j * WeylHeisenberg.rootOfUnity (v * (e i - e j)) := by
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, WeylHeisenberg.rootOfUnity_star]
          rw [mul_comm (WeylHeisenberg.rootOfUnity _), mul_assoc, ← WeylHeisenberg.rootOfUnity_add]
          congr 2; ring
        · intro _ _ hr; simp [Ne.symm hr]
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · intro _ _ hr; simp [Ne.symm hr]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul, sub_eq_zero, e.injective.eq_iff,
      ZMod.card]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    by_cases hij : i = j
    · subst hij; simp; field_simp [hk0]
    · simp [hij]
  have havg := reRelEnt_avg_unitary_le hA hB P hPl (fun v ↦ unitary_mul_conjTranspose (hPl v))
  rwa [hpinch A, hpinch B] at havg

/-- For positive semidefinite matrices `A, B`, `Re Tr(A * B) ≥ 0`. -/
theorem re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  let S := CFC.sqrt A
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have htr : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      hS.isHermitian.eq]
  have hpos := hB.mul_mul_conjTranspose_same S
  rw [htr, hpos.isHermitian.trace_eq_sum_eigenvalues]
  simpa using Finset.sum_nonneg fun i _ ↦ hpos.eigenvalues_nonneg i

private lemma re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero {S : Type*} [Fintype S]
    {A B : Matrix S S ℂ} (hA : A.PosDef) (hB : B.PosSemidef) (hB0 : B ≠ 0) :
    0 < Complex.re (B * A).trace := by
  classical
  let R := CFC.sqrt A
  have hR_ps : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have htr : (B * A).trace = (R * B * Rᴴ).trace := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, hR_ps.isHermitian.eq, Matrix.mul_assoc]
  have hpos : (R * B * Rᴴ).PosSemidef := hB.mul_mul_conjTranspose_same R
  have hmul_zero {X : Matrix S S ℂ} (hX : A * X = 0) : X = 0 := by
    ext i j
    have hcol : A *ᵥ (fun k ↦ X k j) = A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      ext k; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hX k) j
    exact congrFun (hA.mulVec_injective hcol) i
  have hne : R * B * Rᴴ ≠ 0 := by
    intro h0
    have hmul : A * B * A = 0 := by
      calc A * B * A = R * (R * B * Rᴴ) * R := by
            rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hR_ps.isHermitian.eq]
            simp [Matrix.mul_assoc, R]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hAB : A * B = 0 := by
      have h1 : A * (A * B)ᴴ = 0 := by
        have := congrArg Matrix.conjTranspose hmul
        simpa [Matrix.mul_assoc, hA.isHermitian.eq, hB.isHermitian.eq] using this
      simpa using congrArg Matrix.conjTranspose (hmul_zero h1)
    exact hB0 (hmul_zero hAB)
  rw [htr]; exact hpos.re_trace_pos_of_ne_zero hne

private lemma exists_unitary_dilation_povm {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype Ω] [DecidableEq Ω] {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E) (x₀ : Ω) :
    ∃ U : Matrix (Ω × S) (Ω × S) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (x : Ω) (s t : S), U (x, s) (x₀, t) = CFC.sqrt (E x) s t := by
  let v : Ω × S → EuclideanSpace ℂ (Ω × S) := fun p ↦
    WithLp.toLp 2 (fun q : Ω × S ↦ CFC.sqrt (E q.1) q.2 p.2)
  let sub : Set (Ω × S) := {p | p.1 = x₀}
  have horth : Orthonormal ℂ (sub.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨x₁, t₁⟩, hx₁⟩ ⟨⟨x₂, t₂⟩, hx₂⟩
    dsimp only [sub] at hx₁ hx₂; cases hx₁; cases hx₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    have hsum : ∑ x : Ω, ∑ s : S,
        CFC.sqrt (E x) s t₂ * star (CFC.sqrt (E x) s t₁) = (∑ x : Ω, E x) t₁ t₂ := by
      rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hS : (CFC.sqrt (E x)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      calc ∑ s : S, CFC.sqrt (E x) s t₂ * star (CFC.sqrt (E x) s t₁)
          = ((CFC.sqrt (E x))ᴴ * CFC.sqrt (E x)) t₁ t₂ := by
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
        _ = E x t₁ t₂ := by rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self (E x) (hE.1 x).nonneg]
    change ∑ x : Ω, ∑ s : S, CFC.sqrt (E x) s t₂ * star (CFC.sqrt (E x) s t₁) = _
    rw [hsum, hE.2, Matrix.one_apply]; by_cases h : t₁ = t₂ <;> simp [h]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let U : Matrix (Ω × S) (Ω × S) ℂ := Matrix.of fun p q ↦ (b q).ofLp p
  have hUl : Uᴴ * U = 1 := by
    ext q₁ q₂
    have h1 : (Uᴴ * U) q₁ q₂ = ⟪b q₁, b q₂⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [U, Matrix.conjTranspose_apply, mul_comm]
    rw [h1, orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  refine ⟨U, hUl, unitary_mul_conjTranspose hUl, fun x s t ↦ ?_⟩
  simpa [U, v] using congrArg (fun w : EuclideanSpace ℂ (Ω × S) ↦ w.ofLp (x, s)) (hb (x₀, t) rfl)

private lemma diag_re_pos_of_posDef {α : Type*} [Finite α]
    {Z : Matrix α α ℂ} (hZ : Z.PosDef) (p : α) :
    Z.diag p = ((Complex.re (Z p p) : ℝ) : ℂ) ∧ 0 < Complex.re (Z p p) := by
  classical
  have := Fintype.ofFinite α
  have him : (Z p p).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hZ.isHermitian.eq p) p)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hZ).2 (x := Pi.single p (1 : ℂ)) (by simp)
  refine ⟨Complex.ext rfl (by simp [him]), ?_⟩
  exact (Complex.lt_def.mp (by simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpos)).1

private lemma tendsto_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) :=
  continuous_iff_continuousAt.mpr fun x ↦ tendsto_sum_real s fun i hi ↦ (hf i hi).tendsto x

private lemma continuousOn_vonNeumannEntropy {S : Type*} [Fintype S] [DecidableEq S] :
    ContinuousOn (Matrix.vonNeumannEntropy (n := S) (𝕜 := ℂ))
      {A : Matrix S S ℂ | A.IsHermitian} := by
  have hEq : (Matrix.vonNeumannEntropy (n := S) (𝕜 := ℂ)) =
      (fun A : Matrix S S ℂ ↦ Complex.re A.trace) ∘ cfc Real.negMulLog :=
    funext fun A ↦ Matrix.vonNeumannEntropy_def A
  rw [hEq]
  exact (by simp only [Matrix.trace, Matrix.diag_apply]; fun_prop :
    Continuous fun A : Matrix S S ℂ ↦ Complex.re A.trace).comp_continuousOn
    (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

private lemma tendsto_one_div_add_two : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) = (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ (· + 1) by
    ext n; simp [add_assoc]; norm_num]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

private lemma mix_isHermitian {S : Type*} [Fintype S] [DecidableEq S] {ρ : Matrix S S ℂ}
    (hρ : ρ.IsHermitian) (ε : ℝ) :
    ((1 - ε) • ρ + ε • ((Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hρ.eq]; simp

private lemma mix_posDef {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {ρ : Matrix S S ℂ}
    (hρ : ρ.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((1 - ε) • ρ + ε • ((Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ))).PosDef := by
  rw [add_comm]
  exact ((Matrix.posDef_inv_card_smul_one (m := S) (𝕜 := ℂ)).smul hε0).add_posSemidef
    (hρ.smul (by linarith))

private lemma mix_trace {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {ρ : Matrix S S ℂ}
    (hρ : ρ.trace = 1) (ε : ℝ) :
    ((1 - ε) • ρ + ε • ((Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ))).trace = 1 := by
  simp only [Matrix.trace_add, Matrix.trace_smul, hρ,
    (Matrix.isDensityMatrix_inv_card_smul_one (m := S) (𝕜 := ℂ)).trace, Complex.real_smul]
  norm_cast; ring

private lemma sum_mul_reRelEnt_eq_holevo {ι S : Type*} [Fintype ι] [Fintype S] [DecidableEq S]
    (w : ι → ℝ) {ρ : ι → Matrix S S ℂ} (hρ : ∀ y, (ρ y).IsHermitian) :
    ∑ y, w y * reRelEnt (ρ y) (∑ z, w z • ρ z) =
      (∑ z, w z • ρ z).vonNeumannEntropy - ∑ y, w y * (ρ y).vonNeumannEntropy := by
  have hbarH : (∑ z, w z • ρ z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Matrix.conjTranspose_smul, star_trivial, (hρ z).eq]
  have hterm (y : ι) : w y * reRelEnt (ρ y) (∑ z, w z • ρ z) =
      -(w y * (ρ y).vonNeumannEntropy) -
        w y * Complex.re (ρ y * cfc Real.log (∑ z, w z • ρ z)).trace := by
    rw [reRelEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      (hρ y).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    simp only [RCLike.re_to_complex]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hbar : ∑ y : ι, w y * Complex.re (ρ y * cfc Real.log (∑ z, w z • ρ z)).trace =
      -(∑ z, w z • ρ z).vonNeumannEntropy := by
    rw [hbarH.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
    simp only [RCLike.re_to_complex, neg_neg, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hbar]; ring

private lemma reRelEnt_povm_le {S Ω : Type*} [Fintype S] [DecidableEq S] [Fintype Ω]
    {ρ σ : Matrix S S ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E) (x₀ : Ω)
    (hp : ∀ x, 0 < Complex.re (E x * ρ).trace) (hq : ∀ x, 0 < Complex.re (E x * σ).trace) :
    ∑ x : Ω, Complex.re (E x * ρ).trace *
        Real.log (Complex.re (E x * ρ).trace / Complex.re (E x * σ).trace) ≤
      reRelEnt ρ σ := by
  classical
  obtain ⟨U, hUl, hUr, hUx₀⟩ := exists_unitary_dilation_povm hE x₀
  let τε : ℝ → Matrix Ω Ω ℂ := fun ε ↦
    Matrix.diagonal fun x ↦ (((if x = x₀ then 1 - ε else 0) + ε / (Fintype.card Ω : ℝ) : ℝ) : ℂ)
  let qf : ℝ → Ω → Matrix S S ℂ → ℝ := fun ε x M ↦
    Complex.re ((U * (τε ε ⊗ₖ M) * Uᴴ).partialTraceRight x x)
  have hqf0 (x : Ω) (M : Matrix S S ℂ) : qf 0 x M = Complex.re (E x * M).trace := by
    have hτ0 (x₁ x₂ : Ω) : τε 0 x₁ x₂ = if x₁ = x₀ ∧ x₂ = x₀ then 1 else 0 := by
      by_cases h1 : x₁ = x₀ <;> by_cases h2 : x₂ = x₀
      · subst h1; subst h2; simp [τε]
      · subst h1; simp [τε, h2, Ne.symm h2]
      · subst h2; simp [τε, h1]
      · by_cases h12 : x₁ = x₂ <;> simp [τε, h1, h2, h12]
    dsimp only [qf]; congr 1
    have hblk (s : S) : (U * (τε 0 ⊗ₖ M) * Uᴴ) (x, s) (x, s) =
        (CFC.sqrt (E x) * M * (CFC.sqrt (E x))ᴴ) s s := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, hτ0]
      rw [Finset.sum_eq_single x₀]
      · refine Finset.sum_congr rfl fun t₁ _ ↦ ?_; rw [Finset.sum_eq_single x₀]
        · simp [hUx₀]
        · intro _ _ hx'; simp [hx']
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · intro _ _ hx'; simp [hx']
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hS : (CFC.sqrt (E x)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    calc (U * (τε 0 ⊗ₖ M) * Uᴴ).partialTraceRight x x
        = (CFC.sqrt (E x) * M * (CFC.sqrt (E x))ᴴ).trace := by
            simp_rw [Matrix.partialTraceRight_apply, hblk]; rfl
      _ = (E x * M).trace := by
            rw [hS.isHermitian.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
              CFC.sqrt_mul_sqrt_self (E x) (hE.1 x).nonneg]
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ∑ x : Ω, qf ε x ρ * Real.log (qf ε x ρ / qf ε x σ) ≤ reRelEnt ρ σ := by
    have : Nonempty Ω := ⟨x₀⟩
    have : Nonempty S := by
      by_contra h; rw [not_nonempty_iff] at h; have := hp x₀; simp [Matrix.trace] at this
    have hτ_pd : (τε ε).PosDef := by
      rw [Matrix.posDef_diagonal_iff]; intro x
      have hpos : 0 < (if x = x₀ then 1 - ε else 0) + ε / (Fintype.card Ω : ℝ) := by
        have : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
        split_ifs <;> positivity
      exact Complex.lt_def.mpr ⟨by simpa using hpos, rfl⟩
    have hτ_tr : (τε ε).trace = 1 := by
      rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, Finset.sum_add_distrib]
      have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [Finset.sum_const, mul_div_cancel₀ _ hcard]
    have hX : (U * (τε ε ⊗ₖ ρ) * Uᴴ).PosDef := posDef_conj_unitary (hτ_pd.kronecker hρ) hUr
    have hY : (U * (τε ε ⊗ₖ σ) * Uᴴ).PosDef := posDef_conj_unitary (hτ_pd.kronecker hσ) hUr
    have hXpt := posDef_partialTraceRight hX; have hYpt := posDef_partialTraceRight hY
    have hchain : reRelEnt (Matrix.diagonal (U * (τε ε ⊗ₖ ρ) * Uᴴ).partialTraceRight.diag)
        (Matrix.diagonal (U * (τε ε ⊗ₖ σ) * Uᴴ).partialTraceRight.diag) ≤ reRelEnt ρ σ := by
      refine (reRelEnt_diagonal_le hXpt hYpt).trans <|
        (reRelEnt_partialTraceRight_le hX hY).trans_eq ?_
      rw [reRelEnt_conj_unitary hUl]
      have hsw (M : Matrix S S ℂ) : (τε ε ⊗ₖ M) = (M ⊗ₖ τε ε).submatrix
          (Equiv.prodComm Ω S) (Equiv.prodComm Ω S) := by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_comm]
      rw [hsw ρ, hsw σ, reRelEnt_submatrix_equiv, reRelEnt_kronecker_right hρ hσ hτ_pd hτ_tr]
    refine le_trans (le_of_eq ?_) hchain
    have hsub : (Matrix.diagonal fun x : Ω ↦ (Real.log (qf ε x ρ) : ℂ)) -
        (Matrix.diagonal fun x : Ω ↦ (Real.log (qf ε x σ) : ℂ)) =
        Matrix.diagonal fun x : Ω ↦ (Real.log (qf ε x ρ) : ℂ) - (Real.log (qf ε x σ) : ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [reRelEnt,
      show Matrix.diagonal (U * (τε ε ⊗ₖ ρ) * Uᴴ).partialTraceRight.diag =
          Matrix.diagonal fun x : Ω ↦ ((qf ε x ρ : ℝ) : ℂ)
        from congrArg Matrix.diagonal (funext fun x ↦ (diag_re_pos_of_posDef hXpt x).1),
      show Matrix.diagonal (U * (τε ε ⊗ₖ σ) * Uᴴ).partialTraceRight.diag =
          Matrix.diagonal fun x : Ω ↦ ((qf ε x σ : ℝ) : ℂ)
        from congrArg Matrix.diagonal (funext fun x ↦ (diag_re_pos_of_posDef hYpt x).1),
      cfc_diagonal_ofReal, cfc_diagonal_ofReal, hsub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxp : 0 < qf ε x ρ := (diag_re_pos_of_posDef hXpt x).2
    have hxq : 0 < qf ε x σ := (diag_re_pos_of_posDef hYpt x).2
    rw [Real.log_div (ne_of_gt hxp) (ne_of_gt hxq)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, mul_zero, sub_zero]
  have hτ_c : Continuous τε := by
    refine continuous_matrix fun x₁ x₂ ↦ ?_; simp only [τε, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hqf_c (x : Ω) (M : Matrix S S ℂ) : Continuous (fun ε ↦ qf ε x M) := by
    dsimp only [qf]; simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply]; fun_prop
  have hL_cont : ContinuousAt
      (fun ε : ℝ ↦ ∑ x : Ω, qf ε x ρ * Real.log (qf ε x ρ / qf ε x σ)) 0 := by
    refine tendsto_sum_real _ fun x _ ↦ ?_
    have h1 := (hqf_c x ρ).continuousAt (x := 0); have h2 := (hqf_c x σ).continuousAt (x := 0)
    exact h1.mul ((h1.div h2 (by rw [hqf0]; exact ne_of_gt (hq x))).log
      (by simp only [Pi.div_apply, hqf0]; exact div_ne_zero (ne_of_gt (hp x)) (ne_of_gt (hq x))))
  simpa [hqf0] using le_of_tendsto_of_tendsto (hL_cont.tendsto.comp tendsto_one_div_add_two)
    tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦
      hstep (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))

/-- **Holevo's bound**: for any finite ensemble `(w, ρ)` of density matrices on `S` and any finite
POVM `E : Ω → Matrix S S ℂ`, the classical mutual information `I(X : Y)` of
`P(x, y) = w y * Re Tr(E x * ρ y)` is bounded above by the Holevo quantity
`S(∑ y, w y • ρ y) - ∑ y, w y * S(ρ y)`. -/
theorem holevo_bound_ensemble {ι S Ω : Type*} [Fintype ι] [Fintype S] [DecidableEq S] [Fintype Ω]
    {w : ι → ℝ} (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : ∑ y, w y = 1)
    {ρ : ι → Matrix S S ℂ} (hρ : ∀ y, (ρ y).IsDensityMatrix)
    {E : Ω → Matrix S S ℂ} (hE : Matrix.IsPOVM E) :
    (∑ x : Ω, Real.negMulLog (Complex.re (E x * ∑ y, w y • ρ y).trace)) +
        (∑ y : ι, Real.negMulLog (w y)) -
        (∑ x : Ω, ∑ y : ι, Real.negMulLog (w y * Complex.re (E x * ρ y).trace)) ≤
      (∑ y, w y • ρ y).vonNeumannEntropy - ∑ y, w y * (ρ y).vonNeumannEntropy := by
  classical
  have : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hw_sum
  obtain ⟨y₀⟩ := ‹Nonempty ι›; have : Nonempty S := (hρ y₀).nonempty
  let Ω' := {x : Ω // E x ≠ 0}; let E' : Ω' → Matrix S S ℂ := fun x ↦ E x.1
  have hE'_sum : ∑ x : Ω', E' x = 1 := by
    rw [← hE.2, ← Finset.sum_subtype (Finset.univ.filter fun x : Ω ↦ E x ≠ 0) (by simp)]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by simpa using hx
  have hE' : Matrix.IsPOVM E' := ⟨fun x ↦ hE.1 x.1, hE'_sum⟩
  have hΩ'_ne : Nonempty Ω' := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : (1 : Matrix S S ℂ) = 0 := by simpa using hE'_sum.symm
    obtain ⟨s₀⟩ := ‹Nonempty S›; simpa using congrFun (congrFun h1 s₀) s₀
  obtain ⟨x₀'⟩ := hΩ'_ne
  let ρbar : Matrix S S ℂ := ∑ y, w y • ρ y
  let τ : Matrix S S ℂ := (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
  let ρε : ℝ → ι → Matrix S S ℂ := fun ε y ↦ (1 - ε) • ρ y + ε • τ
  let ρbarε : ℝ → Matrix S S ℂ := fun ε ↦ (1 - ε) • ρbar + ε • τ
  have hbar_dm : ρbar.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
      Matrix.PosSemidef.zero fun z _ ↦ (hρ z).posSemidef.smul (hw_nn z), by
      simp only [ρbar, Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul, (hρ _).trace,
        mul_one, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]⟩
  have hbar_eq (ε : ℝ) : ρbarε ε = ∑ y, w y • ρε ε y := by
    simp only [ρbarε, ρbar, ρε, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum,
      one_smul]; congr 1; simp_rw [Finset.smul_sum, smul_comm (1 - ε)]
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      (∑ x : Ω, Real.negMulLog (Complex.re (E x * ρbarε ε).trace)) +
          (∑ y : ι, Real.negMulLog (w y)) -
          (∑ x : Ω, ∑ y : ι, Real.negMulLog (w y * Complex.re (E x * ρε ε y).trace)) ≤
        (ρbarε ε).vonNeumannEntropy - ∑ y, w y * (ρε ε y).vonNeumannEntropy := by
    have hρ_pd (y : ι) : (ρε ε y).PosDef := mix_posDef (hρ y).posSemidef hε0 hε1
    have hbar_pd : (ρbarε ε).PosDef := mix_posDef hbar_dm.posSemidef hε0 hε1
    have hkl : ∑ y : ι, w y * ∑ x : Ω', Complex.re (E' x * ρε ε y).trace *
          Real.log (Complex.re (E' x * ρε ε y).trace / Complex.re (E' x * ρbarε ε).trace) ≤
        (ρbarε ε).vonNeumannEntropy - ∑ y, w y * (ρε ε y).vonNeumannEntropy := by
      rw [hbar_eq ε, ← sum_mul_reRelEnt_eq_holevo w fun y ↦ (hρ_pd y).isHermitian]
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn y)
      rw [← hbar_eq ε]
      exact reRelEnt_povm_le (hρ_pd y) hbar_pd hE' x₀'
        (fun x ↦ re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero (hρ_pd y) (hE.1 x.1) x.2)
        (fun x ↦ re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hbar_pd (hE.1 x.1) x.2)
    have hsum_x (y : ι) : ∑ x : Ω', Complex.re (E' x * ρε ε y).trace = 1 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE'_sum, Matrix.one_mul,
        mix_trace (hρ y).trace ε, Complex.one_re]
    have hsum_y (x : Ω') : ∑ y : ι, w y * Complex.re (E' x * ρε ε y).trace =
        Complex.re (E' x * ρbarε ε).trace := by
      rw [hbar_eq ε]; simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have hterm_y (y : ι) : w y * ∑ x : Ω', Complex.re (E' x * ρε ε y).trace *
          Real.log (Complex.re (E' x * ρε ε y).trace / Complex.re (E' x * ρbarε ε).trace) =
        Real.negMulLog (w y) - ∑ x : Ω', Real.negMulLog (w y * Complex.re (E' x * ρε ε y).trace) -
          ∑ x : Ω', w y * Complex.re (E' x * ρε ε y).trace *
            Real.log (Complex.re (E' x * ρbarε ε).trace) := by
      by_cases hwy : w y = 0
      · simp [hwy]
      · have hwy_pos : 0 < w y := lt_of_le_of_ne (hw_nn y) (Ne.symm hwy)
        rw [Finset.mul_sum]
        have h1 : ∀ x : Ω', w y * (Complex.re (E' x * ρε ε y).trace *
              Real.log (Complex.re (E' x * ρε ε y).trace / Complex.re (E' x * ρbarε ε).trace)) =
            Real.negMulLog (w y) * Complex.re (E' x * ρε ε y).trace -
              Real.negMulLog (w y * Complex.re (E' x * ρε ε y).trace) -
              w y * Complex.re (E' x * ρε ε y).trace *
                Real.log (Complex.re (E' x * ρbarε ε).trace) := fun x ↦ by
          have hp := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero (hρ_pd y) (hE.1 x.1) x.2
          have hq := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hbar_pd (hE.1 x.1) x.2
          rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.negMulLog, Real.negMulLog,
            Real.log_mul (ne_of_gt hwy_pos) (ne_of_gt hp)]; ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_x y, mul_one]
    have hext (g : Ω → ℝ) (hg : ∀ x, E x = 0 → g x = 0) : ∑ x : Ω', g x.1 = ∑ x : Ω, g x := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun x : Ω ↦ E x ≠ 0) (by simp)]
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hg x (by simpa using hx)
    refine le_trans (le_of_eq ?_) hkl
    rw [← hext (fun x ↦ Real.negMulLog (Complex.re (E x * ρbarε ε).trace)) (fun _ h ↦ by simp [h]),
      ← hext (fun x ↦ ∑ y : ι, Real.negMulLog (w y * Complex.re (E x * ρε ε y).trace))
        (fun _ h ↦ by simp [h])]
    simp_rw [hterm_y, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y (x : Ω') ↦ Real.negMulLog (w y * Complex.re (E' x * ρε ε y).trace)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y (x : Ω') ↦ w y * Complex.re (E' x * ρε ε y).trace *
          Real.log (Complex.re (E' x * ρbarε ε).trace))]
    simp_rw [← Finset.sum_mul, hsum_y, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    dsimp only [E']; ring
  have hρ_c (y : ι) : Continuous (fun ε ↦ ρε ε y) := by dsimp [ρε]; fun_prop
  have hbar_c : Continuous ρbarε := by dsimp [ρbarε]; fun_prop
  have htr_c (x : Ω) (f : ℝ → Matrix S S ℂ) (hf : Continuous f) :
      Continuous (fun ε ↦ Complex.re (E x * f ε).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop
  have hL_cont : Continuous (fun ε : ℝ ↦
      (∑ x : Ω, Real.negMulLog (Complex.re (E x * ρbarε ε).trace)) +
        (∑ y : ι, Real.negMulLog (w y)) -
        (∑ x : Ω, ∑ y : ι, Real.negMulLog (w y * Complex.re (E x * ρε ε y).trace))) :=
    ((continuous_sum_real _ fun x _ ↦ Real.continuous_negMulLog.comp (htr_c x ρbarε hbar_c)).add
      continuous_const).sub
      (continuous_sum_real _ fun x _ ↦ continuous_sum_real _ fun y _ ↦
        Real.continuous_negMulLog.comp (continuous_const.mul (htr_c x (fun ε ↦ ρε ε y) (hρ_c y))))
  have hR_cont : Continuous (fun ε : ℝ ↦
      (ρbarε ε).vonNeumannEntropy - ∑ y, w y * (ρε ε y).vonNeumannEntropy) :=
    (continuousOn_vonNeumannEntropy.comp_continuous hbar_c
      (mix_isHermitian hbar_dm.isHermitian)).sub
      (continuous_sum_real _ fun y _ ↦ continuous_const.mul
        (continuousOn_vonNeumannEntropy.comp_continuous (hρ_c y)
          (mix_isHermitian (hρ y).isHermitian)))
  simpa [ρε, ρbarε] using le_of_tendsto_of_tendsto
    ((hL_cont.tendsto 0).comp tendsto_one_div_add_two)
    ((hR_cont.tendsto 0).comp tendsto_one_div_add_two) (Filter.Eventually.of_forall fun n ↦
      hstep (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))

/-- The Holevo quantity of any finite ensemble of density matrices on `S` is at most
`Real.log (Fintype.card S)`. -/
theorem holevo_quantity_le_log_card {ι S : Type*} [Fintype ι] [Fintype S] [DecidableEq S]
    {w : ι → ℝ} (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : ∑ y, w y = 1)
    {ρ : ι → Matrix S S ℂ} (hρ : ∀ y, (ρ y).IsDensityMatrix) :
    (∑ y, w y • ρ y).vonNeumannEntropy - ∑ y, w y * (ρ y).vonNeumannEntropy ≤
      Real.log (Fintype.card S) := by
  have hbar : (∑ y, w y • ρ y).IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
        Matrix.PosSemidef.zero fun y _ ↦ (hρ y).posSemidef.smul (hw_nn y)
    · simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul, (hρ _).trace,
        mul_one, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]
  linarith [hbar.vonNeumannEntropy_le_log_card,
    Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) ↦
      mul_nonneg (hw_nn y) (hρ y).vonNeumannEntropy_nonneg]

/-! ### 3. Quantum Pinsker's Inequality and Ensemble QC Pinsker Inequality -/

section QuantumPinsker

private lemma two_mul_sq_sub_le_binaryKL {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let f : ℝ → ℝ := fun x ↦
    p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)) - 2 * (p - x) ^ 2
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt f ((x - p) * (1 - 4 * x * (1 - x)) / (x * (1 - x))) x := by
    have hx0 : x ≠ 0 := ne_of_gt hx.1; have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    have h1 : HasDerivAt (fun t ↦ p * Real.log (p / t)) (-(p / x)) x := by
      have hd : HasDerivAt (fun t ↦ p / t) (-(p / x ^ 2)) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul p
      convert (hd.log (div_ne_zero (ne_of_gt hp0) hx0)).const_mul p using 1
      field_simp [hx0, ne_of_gt hp0]
    have h2 : HasDerivAt (fun t ↦ (1 - p) * Real.log ((1 - p) / (1 - t)))
        ((1 - p) / (1 - x)) x := by
      have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
      have hd : HasDerivAt (fun t ↦ (1 - p) / (1 - t)) ((1 - p) / (1 - x) ^ 2) x := by
        simpa [div_eq_mul_inv] using (hsub.inv h1x).const_mul (1 - p)
      convert (hd.log (div_ne_zero (ne_of_gt h1p) h1x)).const_mul (1 - p) using 1
      field_simp [h1x, ne_of_gt h1p]
    have h3 : HasDerivAt (fun t ↦ 2 * (p - t) ^ 2) (-(4 * (p - x))) x := by
      have hsub : HasDerivAt (fun t ↦ p - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub p
      convert ((hsub.pow 2).const_mul 2) using 1; ring
    convert (h1.add h2).sub h3 using 1; field_simp [hx0, h1x]; ring
  have hfp : f p = 0 := by simp [f, div_self (ne_of_gt hp0), div_self (ne_of_gt h1p)]
  suffices 0 ≤ f q by dsimp only [f] at this; linarith
  rcases le_total q p with hqp | hpq
  · have hanti : AntitoneOn f (Set.Icc q p) := antitoneOn_of_deriv_nonpos (convex_Icc q p)
      (fun x hx ↦ (hderiv x ⟨lt_of_lt_of_le hq0 hx.1, lt_of_le_of_lt hx.2 hp1⟩)
        |>.continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hderiv x ⟨lt_trans hq0 hx.1,
        lt_trans hx.2 hp1⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0 hx.1, lt_trans hx.2 hp1⟩
        rw [(hderiv x hx').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
          (by nlinarith [sq_nonneg (2 * x - 1)])) (mul_nonneg hx'.1.le (sub_nonneg.mpr hx'.2.le)))
    simpa [hfp] using hanti (Set.left_mem_Icc.mpr hqp) (Set.right_mem_Icc.mpr hqp) hqp
  · have hmono : MonotoneOn f (Set.Icc p q) := monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun x hx ↦ (hderiv x ⟨lt_of_lt_of_le hp0 hx.1, lt_of_le_of_lt hx.2 hq1⟩)
        |>.continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (hderiv x ⟨lt_trans hp0 hx.1,
        lt_trans hx.2 hq1⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp0 hx.1, lt_trans hx.2 hq1⟩
        rw [(hderiv x hx').deriv]
        exact div_nonneg (mul_nonneg (by linarith [hx.1]) (by nlinarith [sq_nonneg (2 * x - 1)]))
          (mul_nonneg hx'.1.le (sub_nonneg.mpr hx'.2.le)))
    simpa [hfp] using hmono (Set.left_mem_Icc.mpr hpq) (Set.right_mem_Icc.mpr hpq) hpq

private lemma schattenNorm_one_sub_sq_le_two_mul_reRelEnt_of_posDef {S : Type*} [Fintype S]
    [DecidableEq S] {ρ σ : Matrix S S ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_tr : ρ.trace = 1) (hσ_tr : σ.trace = 1) :
    Matrix.schattenNorm 1 (ρ - σ) ^ 2 ≤ 2 * reRelEnt ρ σ := by
  by_cases hEq : ρ = σ
  · subst hEq; simp [reRelEnt, Matrix.schattenNorm_zero zero_lt_one]
  let Δ : Matrix S S ℂ := ρ - σ
  have hΔ : Δ.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let indPos : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else 0
  let indNeg : ℝ → ℝ := fun t ↦ if 0 ≤ t then 0 else 1
  let P : Matrix S S ℂ := cfc indPos Δ; let Q : Matrix S S ℂ := cfc indNeg Δ
  have hP_ps : P.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ by
    dsimp only [indPos]; split_ifs <;> norm_num
  have hQ_ps : Q.PosSemidef := Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ by
    dsimp only [indNeg]; split_ifs <;> norm_num
  have hPQ : P + Q = 1 := by
    rw [show P = hΔ.cfc indPos from hΔ.cfc_eq indPos,
      show Q = hΔ.cfc indNeg from hΔ.cfc_eq indNeg,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_add]
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ indPos ∘ hΔ.eigenvalues) : Matrix S S ℂ) +
        Matrix.diagonal (RCLike.ofReal ∘ indNeg ∘ hΔ.eigenvalues) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
          Matrix.one_apply_eq, indPos, indNeg]; split_ifs <;> simp
      · simp [hij]
    rw [hdiag, map_one]
  have hE : Matrix.IsPOVM (fun b : Bool ↦ if b then P else Q) :=
    ⟨fun b ↦ by cases b <;> assumption, by simpa [add_comm] using hPQ⟩
  have hΔ_tr : Complex.re Δ.trace = 0 := by simp [Δ, Matrix.trace_sub, hρ_tr, hσ_tr]
  have hPΔ : 2 * Complex.re (P * Δ).trace = Matrix.schattenNorm 1 Δ := by
    have h1 : Complex.re (P * Δ).trace = ∑ i, indPos (hΔ.eigenvalues i) * hΔ.eigenvalues i := by
      rw [show P * Δ = cfc (fun t ↦ indPos t * t) Δ from hΔ.cfc_mul indPos, hΔ.trace_cfc,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.coe_algebraMap]
    have h2 : ∑ i, hΔ.eigenvalues i = 0 := by
      simpa [hΔ_tr] using (congrArg Complex.re hΔ.trace_eq_sum_eigenvalues).symm
    rw [h1, schattenNorm_one_eq_sum_abs_eigenvalues hΔ]
    have hcomb : ∑ i, (|hΔ.eigenvalues i| + hΔ.eigenvalues i) =
        2 * ∑ i, indPos (hΔ.eigenvalues i) * hΔ.eigenvalues i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [indPos]; split_ifs with hi
      · rw [abs_of_nonneg hi]; ring
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    rw [Finset.sum_add_distrib, h2, add_zero] at hcomb; exact hcomb.symm
  have hnorm_pos : 0 < Matrix.schattenNorm 1 Δ := lt_of_le_of_ne (Matrix.schattenNorm_nonneg 1 Δ)
    (Ne.symm fun h0 ↦ sub_ne_zero.mpr hEq ((Matrix.schattenNorm_eq_zero_iff zero_lt_one).mp h0))
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero] at hPΔ; linarith
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    rw [show P = 1 by simpa [h0] using hPQ, Matrix.one_mul, hΔ_tr, mul_zero] at hPΔ; linarith
  have hp_pos := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hρ hP_ps hP_ne
  have h1p_pos := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hρ hQ_ps hQ_ne
  have hq_pos := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hσ hP_ps hP_ne
  have h1q_pos := re_trace_mul_pos_of_posDef_of_posSemidef_ne_zero hσ hQ_ps hQ_ne
  have hsum {M : Matrix S S ℂ} (hM : M.trace = 1) :
      Complex.re (P * M).trace + Complex.re (Q * M).trace = 1 := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hPQ, Matrix.one_mul, hM,
      Complex.one_re]
  have hp_sum := hsum hρ_tr; have hq_sum := hsum hσ_tr
  have hkl := reRelEnt_povm_le hρ hσ hE true
    (fun b ↦ by cases b <;> simpa using ‹_›) (fun b ↦ by cases b <;> simpa using ‹_›)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hkl
  have hpin := two_mul_sq_sub_le_binaryKL hp_pos (by linarith) hq_pos (by linarith)
  rw [show 1 - Complex.re (P * ρ).trace = Complex.re (Q * ρ).trace by linarith,
    show 1 - Complex.re (P * σ).trace = Complex.re (Q * σ).trace by linarith] at hpin
  have hsq : Matrix.schattenNorm 1 Δ ^ 2 = 4 * (Complex.re (P * ρ).trace -
      Complex.re (P * σ).trace) ^ 2 := by
    rw [← hPΔ, show Complex.re (P * ρ).trace - Complex.re (P * σ).trace = Complex.re (P * Δ).trace
      by simp [Δ, Matrix.mul_sub, Matrix.trace_sub]]; ring
  linarith

/-- **Quantum Pinsker's inequality** for arbitrary density matrices:
`((‖ρ - σ‖₁ ^ 2 / 2 : ℝ) : EReal) ≤ D(ρ ‖ σ)`. -/
theorem schattenNorm_one_sub_sq_div_two_le_relativeEntropy {S : Type*} [Fintype S] [DecidableEq S]
    {ρ σ : Matrix S S ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (((Matrix.schattenNorm 1 (ρ - σ) ^ 2 / 2 : ℝ) : EReal)) ≤ Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]; exact le_top
  rw [Matrix.relativeEntropy_of_ker_le hker, EReal.coe_le_coe_iff]
  have : Nonempty S := hρ.nonempty
  have hρ_sa : IsSelfAdjoint ρ := Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian
  have hσ_sa : IsSelfAdjoint σ := Matrix.isHermitian_iff_isSelfAdjoint.mp hσ.isHermitian
  let τ : Matrix S S ℂ := (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
  let ρε : ℝ → Matrix S S ℂ := fun ε ↦ (1 - ε) • ρ + ε • τ
  let σε : ℝ → Matrix S S ℂ := fun ε ↦ (1 - ε) • σ + ε • τ
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      Matrix.schattenNorm 1 (ρε ε - σε ε) ^ 2 / 2 ≤ reRelEnt (ρε ε) (σε ε) := by
    linarith [schattenNorm_one_sub_sq_le_two_mul_reRelEnt_of_posDef
      (mix_posDef hρ.posSemidef hε0 hε1) (mix_posDef hσ.posSemidef hε0 hε1)
      (mix_trace hρ.trace ε) (mix_trace hσ.trace ε)]
  have hL (ε : ℝ) (hε1 : ε ≤ 1) :
      Matrix.schattenNorm 1 (ρε ε - σε ε) = (1 - ε) * Matrix.schattenNorm 1 (ρ - σ) := by
    rw [show ρε ε - σε ε = (1 - ε) • (ρ - σ) by simp only [ρε, σε, smul_sub]; abel,
      schattenNorm_one_real_smul, abs_of_nonneg (by linarith)]
  have hR_lim : Tendsto (fun ε : ℝ ↦ reRelEnt (ρε ε) (σε ε)) (𝓝[>] 0) (𝓝 (reRelEnt ρ σ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ -(ρε ε).vonNeumannEntropy) (𝓝[>] 0)
        (𝓝 (-ρ.vonNeumannEntropy)) := by
      have hρc : Continuous ρε := by dsimp [ρε]; fun_prop
      simpa [ρε] using (((continuousOn_vonNeumannEntropy.comp_continuous hρc
        (mix_isHermitian hρ.isHermitian)).tendsto 0).neg).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hre_split {A B : Matrix S S ℂ} (hA : A.IsHermitian) :
        reRelEnt A B = -A.vonNeumannEntropy - Complex.re (A * cfc Real.log B).trace := by
      rw [reRelEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        hA.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; simp only [RCLike.re_to_complex]; ring
    let d : ℝ := (Fintype.card S : ℝ)
    have hcfc_σε (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
        cfc Real.log (σε ε) = cfc (fun t : ℝ ↦ Real.log ((1 - ε) * t + ε / d)) σ := by
      have hlin : σε ε = cfc (fun t : ℝ ↦ (1 - ε) * t + ε / d) σ := by
        rw [cfc_add (f := fun t : ℝ ↦ (1 - ε) * t) (g := fun _ : ℝ ↦ ε / d) (a := σ)
            (hf := (continuous_const.mul continuous_id).continuousOn) (hg := continuousOn_const),
          cfc_const_mul (1 - ε) (fun t : ℝ ↦ t) σ, cfc_id' ℝ σ hσ_sa,
          cfc_const (ε / d) σ, Algebra.algebraMap_eq_smul_one]
        simp only [σε, τ, d, smul_smul, div_eq_mul_inv]
      rw [hlin, ← cfc_comp (g := Real.log) (f := fun t : ℝ ↦ (1 - ε) * t + ε / d) (a := σ)
          (hg := Real.continuousOn_log.mono fun y hy ↦ by
            obtain ⟨t, ht, rfl⟩ := hy
            rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
            obtain ⟨j, rfl⟩ := ht
            have h1m : 0 ≤ 1 - ε := by linarith
            have ht0 : 0 ≤ hσ.isHermitian.eigenvalues j := hσ.posSemidef.eigenvalues_nonneg j
            have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
            exact ne_of_gt (by positivity))
          (hf := ((continuous_const.mul continuous_id).add continuous_const).continuousOn)
          (ha := hσ_sa)]; rfl
    have hcross_eq (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
        Complex.re (ρε ε * cfc Real.log (σε ε)).trace =
          (1 - ε) * (∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
              Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d) *
              ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) +
          (ε / d) * ∑ j, Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d) := by
      rw [hcfc_σε ε hε0 hε1,
        show ρε ε * cfc (fun t : ℝ ↦ Real.log ((1 - ε) * t + ε / d)) σ =
            (1 - ε) • (ρ * cfc (fun t : ℝ ↦ Real.log ((1 - ε) * t + ε / d)) σ) +
            (ε / d) • cfc (fun t : ℝ ↦ Real.log ((1 - ε) * t + ε / d)) σ by
          simp only [ρε, τ, d, Matrix.add_mul, Matrix.smul_mul, smul_smul, div_eq_mul_inv,
            Matrix.one_mul],
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
        Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      congr 1
      · congr 1
        have hspec := Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian
          (fun x : ℝ ↦ x) (fun t : ℝ ↦ Real.log ((1 - ε) * t + ε / d))
        rwa [cfc_id' ℝ ρ hρ_sa] at hspec
      · congr 1; rw [hσ.isHermitian.trace_cfc, Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.coe_algebraMap]
    have hcross0 : Complex.re (ρ * cfc Real.log σ).trace =
        ∑ i, ∑ j, hρ.isHermitian.eigenvalues i * Real.log (hσ.isHermitian.eigenvalues j) *
          ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
      have hspec := Matrix.IsHermitian.re_trace_cfc_mul_cfc hρ.isHermitian hσ.isHermitian
        (fun x : ℝ ↦ x) Real.log
      rwa [cfc_id' ℝ ρ hρ_sa] at hspec
    have hlin_tend (j : S) : Tendsto (fun ε : ℝ ↦ (1 - ε) * hσ.isHermitian.eigenvalues j + ε / d)
        (𝓝[>] 0) (𝓝 (hσ.isHermitian.eigenvalues j)) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        (1 - ε) * hσ.isHermitian.eigenvalues j + ε / d).tendsto 0).mono_left nhdsWithin_le_nhds
    have hpart1 : Tendsto (fun ε : ℝ ↦
        ∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
          Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d) *
          ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2)
        (𝓝[>] 0) (𝓝 (Complex.re (ρ * cfc Real.log σ).trace)) := by
      rw [hcross0]; refine tendsto_sum_real _ fun i _ ↦ tendsto_sum_real _ fun j _ ↦ ?_
      by_cases hσj : hσ.isHermitian.eigenvalues j = 0
      · by_cases hij :
            ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ = 0
        · simp [hij]
        · simp [hρ.isHermitian.eigenvalues_eq_zero_of_inner_ne_zero hσ.isHermitian hker hij hσj]
      · exact (tendsto_const_nhds.mul ((hlin_tend j).log hσj)).mul tendsto_const_nhds
    have hpart2 : Tendsto (fun ε : ℝ ↦
        (ε / d) * ∑ j, Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d))
        (𝓝[>] 0) (𝓝 0) := by
      rw [show (fun ε : ℝ ↦ (ε / d) * ∑ j, Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j +
            ε / d)) = fun ε ↦ ∑ j : S, (ε / d) * Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j +
            ε / d) from funext fun ε ↦ Finset.mul_sum _ _ _,
        show (0 : ℝ) = ∑ _j : S, (0 : ℝ) by simp]
      refine tendsto_sum_real _ fun j _ ↦ ?_
      by_cases hσj : hσ.isHermitian.eigenvalues j = 0
      · simp only [hσj, mul_zero, zero_add]
        have hc : Continuous (fun ε : ℝ ↦ -Real.negMulLog (ε / d)) :=
          (Real.continuous_negMulLog.comp (by fun_prop)).neg
        simpa [Real.negMulLog] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · have h0 : Tendsto (fun ε : ℝ ↦ ε / d) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ ε / d).tendsto 0).mono_left
            nhdsWithin_le_nhds
        simpa using h0.mul ((hlin_tend j).log hσj)
    have h1m : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ 1 - ε).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hsum_lim : Tendsto (fun ε : ℝ ↦
        (1 - ε) * (∑ i, ∑ j, hρ.isHermitian.eigenvalues i *
            Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d) *
            ‖⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) +
        (ε / d) * ∑ j, Real.log ((1 - ε) * hσ.isHermitian.eigenvalues j + ε / d))
        (𝓝[>] 0) (𝓝 (Complex.re (ρ * cfc Real.log σ).trace)) := by
      simpa using (h1m.mul hpart1).add hpart2
    rw [hre_split hρ.isHermitian]; refine (h1.sub hsum_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hre_split (mix_isHermitian hρ.isHermitian ε), hcross_eq ε hε.1 hε.2]
  have hL_lim : Tendsto (fun ε : ℝ ↦ Matrix.schattenNorm 1 (ρε ε - σε ε) ^ 2 / 2)
      (𝓝[>] 0) (𝓝 (Matrix.schattenNorm 1 (ρ - σ) ^ 2 / 2)) := by
    have ht : Tendsto (fun ε : ℝ ↦ ((1 - ε) * Matrix.schattenNorm 1 (ρ - σ)) ^ 2 / 2)
        (𝓝[>] 0) (𝓝 (Matrix.schattenNorm 1 (ρ - σ) ^ 2 / 2)) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
        ((1 - ε) * Matrix.schattenNorm 1 (ρ - σ)) ^ 2 / 2).tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; rw [hL ε hε.2.le]
  exact le_of_tendsto_of_tendsto hL_lim hR_lim <| by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hstep ε hε.1 hε.2

/-- **Quantum Pinsker's inequality** for arbitrary density matrices with finite relative entropy
(`ker σ ≤ ker ρ`): `‖ρ - σ‖₁ ≤ √(2 * (D(ρ ‖ σ)).toReal)`. -/
theorem schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy {S : Type*} [Fintype S] [DecidableEq S]
    {ρ σ : Matrix S S ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Matrix.schattenNorm 1 (ρ - σ) ≤ Real.sqrt (2 * (Matrix.relativeEntropy ρ σ).toReal) := by
  have h := schattenNorm_one_sub_sq_div_two_le_relativeEntropy hρ hσ
  rw [Matrix.relativeEntropy_of_ker_le hker] at h ⊢
  rw [EReal.coe_le_coe_iff] at h; rw [EReal.toReal_coe]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Quantum Pinsker's inequality** when `σ` is positive definite:
`‖ρ - σ‖₁ ≤ √(2 * (D(ρ ‖ σ)).toReal)`. -/
theorem schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy_of_posDef {S : Type*} [Fintype S]
    [DecidableEq S] {ρ σ : Matrix S S ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef)
    (hσ_tr : σ.trace = 1) :
    Matrix.schattenNorm 1 (ρ - σ) ≤ Real.sqrt (2 * (Matrix.relativeEntropy ρ σ).toReal) :=
  schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy hρ
    (Matrix.isDensityMatrix_iff.mpr ⟨hσ.posSemidef, hσ_tr⟩) <| by
      rw [LinearMap.ker_eq_bot.mpr hσ.mulVec_injective]; exact bot_le

/-- **Quantum-classical ensemble Pinsker inequality**: for any finite ensemble `(w, ρ)` of density
matrices on `S` with average `ρ̄ = ∑ y, w y • ρ y`, the average trace-norm distance to `ρ̄` is
bounded by the square root of twice the Holevo quantity:
`∑ y, w y * ‖ρ y - ρ̄‖₁ ≤ √(2 * (S(ρ̄) - ∑ y, w y * S(ρ y)))`. -/
theorem sum_schattenNorm_one_sub_avg_le_sqrt_two_mul_holevo {ι S : Type*} [Fintype ι] [Fintype S]
    [DecidableEq S] {w : ι → ℝ} (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : ∑ y, w y = 1)
    {ρ : ι → Matrix S S ℂ} (hρ : ∀ y, (ρ y).IsDensityMatrix) :
    ∑ y, w y * Matrix.schattenNorm 1 (ρ y - ∑ z, w z • ρ z) ≤
      Real.sqrt (2 * ((∑ z, w z • ρ z).vonNeumannEntropy -
        ∑ y, w y * (ρ y).vonNeumannEntropy)) := by
  have : Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hw_sum
  obtain ⟨y₀⟩ := ‹Nonempty ι›; have : Nonempty S := (hρ y₀).nonempty
  let ρbar : Matrix S S ℂ := ∑ z, w z • ρ z
  let τ : Matrix S S ℂ := (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
  let ρε : ℝ → ι → Matrix S S ℂ := fun ε y ↦ (1 - ε) • ρ y + ε • τ
  let ρbarε : ℝ → Matrix S S ℂ := fun ε ↦ (1 - ε) • ρbar + ε • τ
  have hbar_dm : ρbar.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
      Matrix.PosSemidef.zero fun z _ ↦ (hρ z).posSemidef.smul (hw_nn z), by
      simp only [ρbar, Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul, (hρ _).trace,
        mul_one, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]⟩
  have hbar_eq (ε : ℝ) : ρbarε ε = ∑ z, w z • ρε ε z := by
    simp only [ρbarε, ρbar, ρε, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum,
      one_smul]; congr 1; simp_rw [Finset.smul_sum, smul_comm (1 - ε)]
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ((1 - ε) * ∑ y, w y * Matrix.schattenNorm 1 (ρ y - ρbar)) ^ 2 ≤
        2 * ((ρbarε ε).vonNeumannEntropy - ∑ y, w y * (ρε ε y).vonNeumannEntropy) := by
    have hρ_pd (y : ι) : (ρε ε y).PosDef := mix_posDef (hρ y).posSemidef hε0 hε1
    have hbar_pd : (ρbarε ε).PosDef := mix_posDef hbar_dm.posSemidef hε0 hε1
    have hL : (1 - ε) * ∑ y, w y * Matrix.schattenNorm 1 (ρ y - ρbar) =
        ∑ y, w y * Matrix.schattenNorm 1 (ρε ε y - ρbarε ε) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show ρε ε y - ρbarε ε = (1 - ε) • (ρ y - ρbar) by simp only [ρε, ρbarε, smul_sub]; abel,
        schattenNorm_one_real_smul, abs_of_nonneg (by linarith)]; ring
    have hcs : (∑ y, w y * Matrix.schattenNorm 1 (ρε ε y - ρbarε ε)) ^ 2 ≤
        ∑ y, w y * Matrix.schattenNorm 1 (ρε ε y - ρbarε ε) ^ 2 := by
      simpa [← mul_assoc, mul_pow, Real.mul_self_sqrt (hw_nn _), Real.sq_sqrt (hw_nn _), hw_sum]
        using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun y ↦ Real.sqrt (w y))
          (fun y ↦ Real.sqrt (w y) * Matrix.schattenNorm 1 (ρε ε y - ρbarε ε))
    rw [hL]; refine hcs.trans ?_
    rw [hbar_eq ε, ← sum_mul_reRelEnt_eq_holevo w fun y ↦ (hρ_pd y).isHermitian, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← hbar_eq ε]
    have hpin := schattenNorm_one_sub_sq_le_two_mul_reRelEnt_of_posDef
      (hρ_pd y) hbar_pd (mix_trace (hρ y).trace ε) (mix_trace hbar_dm.trace ε)
    nlinarith [mul_le_mul_of_nonneg_left hpin (hw_nn y)]
  have hbar_c : Continuous ρbarε := by dsimp [ρbarε]; fun_prop
  have hρ_c (y : ι) : Continuous (fun ε ↦ ρε ε y) := by dsimp [ρε]; fun_prop
  have hL_cont : Continuous (fun ε : ℝ ↦
      ((1 - ε) * ∑ y, w y * Matrix.schattenNorm 1 (ρ y - ρbar)) ^ 2) := by fun_prop
  have hR_cont : Continuous (fun ε : ℝ ↦
      2 * ((ρbarε ε).vonNeumannEntropy - ∑ y, w y * (ρε ε y).vonNeumannEntropy)) :=
    continuous_const.mul <| (continuousOn_vonNeumannEntropy.comp_continuous hbar_c
      (mix_isHermitian hbar_dm.isHermitian)).sub <| continuous_sum_real _ fun y _ ↦
        continuous_const.mul (continuousOn_vonNeumannEntropy.comp_continuous
          (hρ_c y) (mix_isHermitian (hρ y).isHermitian))
  exact Real.le_sqrt_of_sq_le <| by
    simpa [ρε, ρbarε] using le_of_tendsto_of_tendsto
      ((hL_cont.tendsto 0).comp tendsto_one_div_add_two)
      ((hR_cont.tendsto 0).comp tendsto_one_div_add_two) (Filter.Eventually.of_forall fun n ↦
        hstep (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))

end QuantumPinsker
end UhlmannAndHolevo
end Papers.arxiv_2410_08322
