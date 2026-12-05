module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.FBB84Defs
public import Papers.arxiv_2402_18647.FRouting

/-!
# Rank lower bounds on $f$-BB84

Formalizes Definition 8, Lemma 9, Lemma 10, and equation `eq:fBB84bound` (plus its dual via
Hadamard-input symmetry) of `arXiv:2402.18647`, Section 3.2.

## Main definitions

* `Papers.arxiv_2402_18647.postMeasAlice`, `Papers.arxiv_2402_18647.postMeasBob`,
  `Papers.arxiv_2402_18647.fBB84StructureFn`: Definition 8, post-measurement reduced states and
  real-valued structure function `g(x, y) = Tr(ρ_M^0 ρ_M^1) + Tr(ρ_{M'}^0 ρ_{M'}^1)`.

## Main results

* `Papers.arxiv_2402_18647.fBB84StructureFn_eq_zero_iff`: Lemma 9 (`g(x, y) = 0 ↔ f(x, y) = 0`).
* `Papers.arxiv_2402_18647.fBB84StructureFn_eq_sum_prod` &
  `Papers.arxiv_2402_18647.rank_fBB84StructureFn_le`: Lemma 10 (`rank g ≤ 2 d_E^4`).
* `Papers.arxiv_2402_18647.fBB84CostPerfect_ge_quarter_log_rank` (`eq:fBB84bound`) and
  `Papers.arxiv_2402_18647.fBB84CostPerfect_ge_quarter_log_rank_neg`.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Definition 8, Lemma 9, Lemma 10, and rank lower bound (`eq:fBB84bound`) -/

section FBB84RankBounds

/-- Extract the post-measurement block `⟨b|_R ρ_{R κ} |b⟩_R` on register `κ` when the referee
measures `R = Bool` in the computational basis and obtains outcome `b`. -/
def postMeasBlock {κ : Type*} (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) (b : Bool) : Matrix κ κ ℂ :=
  Matrix.of fun i j => ρ (b, i) (b, j)

theorem postMeasBlock_isHermitian {κ : Type*} {ρ : Matrix (Bool × κ) (Bool × κ) ℂ}
    (hρ : ρ.IsHermitian) (b : Bool) : (postMeasBlock ρ b).IsHermitian := by
  ext i j
  simpa only [postMeasBlock, conjTranspose_apply, of_apply] using
    congrFun (congrFun hρ.eq (b, i)) (b, j)

theorem postMeasBlock_posSemidef {κ : Type*} {ρ : Matrix (Bool × κ) (Bool × κ) ℂ}
    (hρ : ρ.PosSemidef) (b : Bool) : (postMeasBlock ρ b).PosSemidef :=
  hρ.submatrix (fun i => (b, i))

/-- Alice's unnormalized post-measurement state `ρ^b_M = ⟨b|_R ρ_{RM} |b⟩_R` (Definition 8). -/
noncomputable def postMeasAlice {X Y : Type*} (P : NLQCProtocol X Y Bool) (x : X) (y : Y)
    (b : Bool) : Matrix P.M P.M ℂ :=
  postMeasBlock (P.midStateAlice x y) b

/-- Bob's unnormalized post-measurement state `ρ^b_{M'} = ⟨b|_R ρ_{RM'} |b⟩_R` (Definition 8). -/
noncomputable def postMeasBob {X Y : Type*} (P : NLQCProtocol X Y Bool) (x : X) (y : Y)
    (b : Bool) : Matrix P.M' P.M' ℂ :=
  postMeasBlock (P.midStateBob x y) b

/-- **Definition 8**: the real-valued `f`-BB84 structure function
`g(x, y) = Tr(ρ_M^0 ρ_M^1) + Tr(ρ_{M'}^0 ρ_{M'}^1)`. -/
noncomputable def fBB84StructureFn {X Y : Type*} (P : NLQCProtocol X Y Bool) (x : X) (y : Y) : ℝ :=
  ((postMeasAlice P x y false * postMeasAlice P x y true).trace).re +
    ((postMeasBob P x y false * postMeasBob P x y true).trace).re

private theorem trace_mul_re_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hTT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = ((S * T)ᴴ * (S * T)).trace := by
    rw [conjTranspose_mul, hS.isHermitian.eq, hT.isHermitian.eq, ← hSS, ← hTT]
    calc
      (S * S * (T * T)).trace = (S * S * T * T).trace := by simp only [Matrix.mul_assoc]
      _ = (T * (S * S * T)).trace := Matrix.trace_mul_comm _ _
      _ = (T * S * (S * T)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  have hpos := (Matrix.posSemidef_conjTranspose_mul_self (S * T)).trace_nonneg
  exact (Complex.nonneg_iff.mp hpos).1

private theorem trace_mul_re_eq_zero_iff_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re = 0 ↔ A * B = 0 := by
  classical
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hTT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace.re = ∑ i : ι, ∑ j : ι, ‖(S * T) i j‖ ^ 2 := by
    have h1 : (A * B).trace = ((S * T)ᴴ * (S * T)).trace := by
      rw [conjTranspose_mul, hS.isHermitian.eq, hT.isHermitian.eq, ← hSS, ← hTT]
      calc
        (S * S * (T * T)).trace = (S * S * T * T).trace := by simp only [Matrix.mul_assoc]
        _ = (T * (S * S * T)).trace := Matrix.trace_mul_comm _ _
        _ = (T * S * (S * T)).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  constructor
  · intro h0
    rw [htr] at h0
    have hST : S * T = 0 := by
      ext i j
      have hi : ∑ j' : ι, ‖(S * T) i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
      have hij : ‖(S * T) i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
      have hnorm : ‖(S * T) i j‖ = 0 := by nlinarith [norm_nonneg ((S * T) i j)]
      exact norm_eq_zero.mp hnorm
    calc
      A * B = S * (S * T) * T := by rw [← hSS, ← hTT]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hST, Matrix.mul_zero, Matrix.zero_mul]
  · intro h0
    rw [h0, Matrix.trace_zero, Complex.zero_re]

/-- Orthogonal support projection `P₀` of a PSD matrix `A`: satisfies `0 ≤ P₀ ≤ 1`, `P₀² = P₀`,
`P₀ A = A`, and `A B = 0 → P₀ B = 0`. -/
private theorem exists_supportProj_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ∃ P₀ : Matrix ι ι ℂ, P₀.PosSemidef ∧ (1 - P₀).PosSemidef ∧ P₀ * P₀ = P₀ ∧
      P₀ * A = A ∧ ∀ B : Matrix ι ι ℂ, A * B = 0 → P₀ * B = 0 := by
  let hH := hA.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary.1
  let ev : ι → ℝ := hH.eigenvalues
  have hU_mem : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hspec : A = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  let ind : ι → ℂ := fun i => if ev i = 0 then 0 else 1
  let pinv : ι → ℂ := fun i => if ev i = 0 then 0 else ((ev i : ℂ)⁻¹)
  let P₀ : Matrix ι ι ℂ := U * diagonal ind * Uᴴ
  let Q₀ : Matrix ι ι ℂ := U * diagonal pinv * Uᴴ
  have hP0_pos : P₀.PosSemidef := by
    have hd : (diagonal ind).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; dsimp only [ind]; split_ifs <;> simp
    exact hd.mul_mul_conjTranspose_same U
  have h1P0_pos : (1 - P₀).PosSemidef := by
    have h1eq : (1 : Matrix ι ι ℂ) - P₀ = U * diagonal (fun i => 1 - ind i) * Uᴴ := by
      have hdiag : diagonal (fun i => (1 : ℂ) - ind i) = 1 - diagonal ind := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [h1eq]
    have hd : (diagonal (fun i => (1 : ℂ) - ind i)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; dsimp only [ind]; split_ifs <;> simp
    exact hd.mul_mul_conjTranspose_same U
  have hP0_sq : P₀ * P₀ = P₀ := by
    calc
      P₀ * P₀ = U * (diagonal ind * (Uᴴ * U) * diagonal ind) * Uᴴ := by
        simp only [P₀, Matrix.mul_assoc]
      _ = U * (diagonal ind * diagonal ind) * Uᴴ := by rw [hU'U, Matrix.mul_one]
      _ = U * diagonal (fun i => ind i * ind i) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
      _ = P₀ := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq, ind]; split_ifs <;> simp
        · simp [hij]
  have hQA_eq_P0 : Q₀ * A = P₀ := by
    calc
      Q₀ * A = U * (diagonal pinv * (Uᴴ * U) * diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [hspec]; simp only [Q₀, Matrix.mul_assoc]
      _ = U * (diagonal pinv * diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]
      _ = U * diagonal (fun i => pinv i * (ev i : ℂ)) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
      _ = P₀ := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, pinv, ind]
          by_cases he : ev i = 0 <;> simp [he]
        · simp [hij]
  have hP0A : P₀ * A = A := by
    calc
      P₀ * A = U * (diagonal ind * (Uᴴ * U) * diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [hspec]; simp only [P₀, Matrix.mul_assoc]
      _ = U * diagonal (fun i => ind i * (ev i : ℂ)) * Uᴴ := by
        rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = A := by
        rw [hspec]; congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, ind]
          by_cases he : ev i = 0 <;> simp [he]
        · simp [hij]
  refine ⟨P₀, hP0_pos, h1P0_pos, hP0_sq, hP0A, fun B hAB => ?_⟩
  rw [← hQA_eq_P0, Matrix.mul_assoc, hAB, Matrix.mul_zero]

/-- Any `2 × 2` PSD matrix `M : Matrix Bool Bool ℂ` with `(M true true).re = 0` is supported
exclusively on the `(false, false)` entry. -/
private theorem posSemidef_bool_eq_single_of_diag_true_zero {M : Matrix Bool Bool ℂ}
    (hM : M.PosSemidef) (h11 : (M true true).re = 0) :
    M = M false false • single false false (1 : ℂ) := by
  have h11_zero : M true true = 0 := by
    have hnn : 0 ≤ M true true := hM.diag_nonneg
    have him : (M true true).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    exact Complex.ext h11 him
  have h01_zero : M false true = 0 := by
    by_contra hne
    -- Evaluate `vᴴ M v ≥ 0` on `v false = 1`, `v true = -(t : ℂ) * star (M false true)`.
    let z := M false true
    have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := ((M false false).re + 1) / (2 * ‖z‖ ^ 2)
    let v : Bool → ℂ := fun b => if b then -((t : ℂ) * star z) else 1
    have hv := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have h10 : M true false = star z := by
      simpa only [conjTranspose_apply, z] using
        (congrFun (congrFun hM.isHermitian.eq true) false).symm
    have hexp : star v ⬝ᵥ (M *ᵥ v) =
        M false false - (2 * t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      have hzz : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [dotProduct, mulVec, Fintype.sum_bool, Pi.star_apply, v, ↓reduceIte,
        Bool.false_eq_true, h11_zero, h10, mul_one, zero_mul, RCLike.star_def,
        map_one, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      calc
        -(↑t * z) * (0 + (starRingEnd ℂ) z) + 1 * (z * -(↑t * (starRingEnd ℂ) z) + M false false)
          = M false false - (2 * t : ℂ) * (z * (starRingEnd ℂ) z) := by ring
        _ = M false false - (2 * t : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hzz]
    rw [hexp] at hv
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at hv
    have hval : 2 * t * ‖z‖ ^ 2 = (M false false).re + 1 := by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      dsimp only [t]; field_simp [hnz]
    linarith
  have h10_zero : M true false = 0 := by
    have h := (congrFun (congrFun hM.isHermitian.eq true) false).symm
    simpa only [conjTranspose_apply, h01_zero, star_zero] using h
  ext a b
  cases a <;> cases b <;> simp [h01_zero, h10_zero, h11_zero]

/-- Helper: trace of `(single b b 1 ⊗ₖ (A ⊗ₖ 1)) * P.midState x y` equals
`Tr(A * postMeasAlice P x y b)`. -/
private theorem trace_single_kronecker_left_midState {X Y : Type*} (P : NLQCProtocol X Y Bool)
    (x : X) (y : Y) (b : Bool) (A : Matrix P.M P.M ℂ) :
    ((single b b (1 : ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix P.M' P.M' ℂ))) * P.midState x y).trace =
      (A * postMeasAlice P x y b).trace := by
  have hmidA := P.midStateAlice_eq_partialTraceRight_midState x y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    postMeasAlice, postMeasBlock, of_apply, hmidA,
    Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    have hcollapse : ∀ m : P.M, ∀ m' : P.M',
        ∑ p : Bool × (P.M × P.M'),
          (single b b (1 : ℂ) b p.1 * (A m p.2.1 * (1 : Matrix P.M' P.M' ℂ) m' p.2.2)) *
            P.midState x y p (b, (m, m')) =
        ∑ n : P.M, A m n * P.midState x y (b, (n, m')) (b, (m, m')) := fun m m' => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type]
        simp only [single_apply, ↓reduceIte, and_self, one_mul, Matrix.one_apply]
        refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_eq_single m']
        · simp
        · intro n' _ hn'; simp [Ne.symm hn']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    trans ∑ m : P.M, ∑ m' : P.M',
        ∑ n : P.M, A m n * P.midState x y (b, (n, m')) (b, (m, m'))
    · exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => hcollapse m m'
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
  · intro r _ hr
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hr]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Helper: trace of `(single b b 1 ⊗ₖ (1 ⊗ₖ B)) * P.midState x y` equals
`Tr(B * postMeasBob P x y b)`. -/
private theorem trace_single_kronecker_right_midState {X Y : Type*} (P : NLQCProtocol X Y Bool)
    (x : X) (y : Y) (b : Bool) (B : Matrix P.M' P.M' ℂ) :
    ((single b b (1 : ℂ) ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ B)) * P.midState x y).trace =
      (B * postMeasBob P x y b).trace := by
  have hmidB := P.midStateBob_eq_partialTraceRight_midState x y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    postMeasBob, postMeasBlock, of_apply, hmidB,
    Cslib.Quantum.partialTraceRight_apply, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodComm_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    have hcollapse : ∀ m : P.M, ∀ m' : P.M',
        ∑ p : Bool × (P.M × P.M'),
          (single b b (1 : ℂ) b p.1 * ((1 : Matrix P.M P.M ℂ) m p.2.1 * B m' p.2.2)) *
            P.midState x y p (b, (m, m')) =
        ∑ n' : P.M', B m' n' * P.midState x y (b, (m, n')) (b, (m, m')) := fun m m' => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type]
        simp only [single_apply, ↓reduceIte, and_self, one_mul, Matrix.one_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hn
          exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hn]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    trans ∑ m : P.M, ∑ m' : P.M',
        ∑ n' : P.M', B m' n' * P.midState x y (b, (m, n')) (b, (m, m'))
    · exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => hcollapse m m'
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [Finset.mul_sum]
  · intro r _ hr
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hr]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem trace_postMeasAlice {X Y : Type*} (P : NLQCProtocol X Y Bool) (x : X) (y : Y) (b : Bool) :
    (postMeasAlice P x y b).trace = (2 : ℂ)⁻¹ := by
  have h := congrFun (congrFun (P.partialTraceRight_midStateAlice x y) b) b
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ↓reduceIte, mul_one, Fintype.card_bool, Nat.cast_ofNat] at h
  simpa only [Matrix.trace, Matrix.diag_apply, postMeasAlice, postMeasBlock, of_apply] using h

theorem trace_postMeasBob {X Y : Type*} (P : NLQCProtocol X Y Bool) (x : X) (y : Y) (b : Bool) :
    (postMeasBob P x y b).trace = (2 : ℂ)⁻¹ := by
  have h := congrFun (congrFun (P.partialTraceRight_midStateBob x y) b) b
  simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ↓reduceIte, mul_one, Fintype.card_bool, Nat.cast_ofNat] at h
  simpa only [Matrix.trace, Matrix.diag_apply, postMeasBob, postMeasBlock, of_apply] using h

private lemma partialTraceRight_one_kronecker_conj {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (E : Matrix B B ℂ) (hE : E.IsHermitian) :
    Cslib.Quantum.partialTraceRight
      (((1 : Matrix A A ℂ) ⊗ₖ E) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ E)ᴴ) =
    Cslib.Quantum.partialTraceRight (((1 : Matrix A A ℂ) ⊗ₖ (E * E)) * ρ) := by
  have hconj : ((1 : Matrix A A ℂ) ⊗ₖ E)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ E := by
    rw [conjTranspose_kronecker, conjTranspose_one, hE.eq]
  ext r₁ r₂
  rw [hconj, Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceRight_apply]
  let B_blk : Matrix B B ℂ := Matrix.of fun p q => ρ (r₁, p) (r₂, q)
  have hL : ∑ b : B, (((1 : Matrix A A ℂ) ⊗ₖ E) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ E)) (r₁, b) (r₂, b) =
      (E * B_blk * E).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
      Matrix.one_apply, B_blk, of_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul]
      refine sum_congr rfl fun b₂ _ => ?_
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · simp
      · intro r₄ _ hr₄
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr₄]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r₃ _ hr₃
      exact Finset.sum_eq_zero fun _ _ => by simp [hr₃]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : ∑ b : B, (((1 : Matrix A A ℂ) ⊗ₖ (E * E)) * ρ) (r₁, b) (r₂, b) =
      ((E * E) * B_blk).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
      Matrix.one_apply, B_blk, of_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · simp
    · intro r₃ _ hr₃
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr₃]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, hR, Matrix.trace_mul_cycle]

private lemma trace_mul_partialTraceRight_one_kronecker {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    (X * Cslib.Quantum.partialTraceRight (((1 : Matrix A A ℂ) ⊗ₖ Y) * ρ)).trace =
    ((X ⊗ₖ Y) * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Cslib.Quantum.partialTraceRight_apply, kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r₂]
  · simp only [↓reduceIte, one_mul]
    exact sum_congr rfl fun b' _ => by ring
  · intro r₃ _ hr₃
    exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr₃]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Lemma 9**: in a perfectly correct (`ε = 0`) qubit `f`-BB84 protocol,
`g(x, y) = 0 ↔ f(x, y) = false`. -/
theorem fBB84StructureFn_eq_zero_iff {X Y : Type*} {P : NLQCProtocol X Y Bool}
    {f : X × Y → Bool} (hP : IsFBB84Correct P f 0) (x : X) (y : Y) :
    fBB84StructureFn P x y = 0 ↔ f (x, y) = false := by
  let ρ := P.midState x y
  have hρ_dm : IsDensityMatrix ρ := P.isDensityMatrix_midState x y
  have hρA0 : (postMeasAlice P x y false).PosSemidef :=
    postMeasBlock_posSemidef (P.isDensityMatrix_midStateAlice x y).posSemidef false
  have hρA1 : (postMeasAlice P x y true).PosSemidef :=
    postMeasBlock_posSemidef (P.isDensityMatrix_midStateAlice x y).posSemidef true
  have hρB0 : (postMeasBob P x y false).PosSemidef :=
    postMeasBlock_posSemidef (P.isDensityMatrix_midStateBob x y).posSemidef false
  have hρB1 : (postMeasBob P x y true).PosSemidef :=
    postMeasBlock_posSemidef (P.isDensityMatrix_midStateBob x y).posSemidef true
  have hnnA : 0 ≤ ((postMeasAlice P x y false * postMeasAlice P x y true).trace).re :=
    trace_mul_re_nonneg_of_posSemidef hρA0 hρA1
  have hnnB : 0 ≤ ((postMeasBob P x y false * postMeasBob P x y true).trace).re :=
    trace_mul_re_nonneg_of_posSemidef hρB0 hρB1
  obtain ⟨ΛM, ΛM', hΛ⟩ := hP x y
  rw [sub_zero] at hΛ
  constructor
  · -- `g(x, y) = 0 → f(x, y) = false` by contradiction via `2 × 2` monogamy!
    intro hg0
    cases hf : f (x, y)
    · rfl
    · exfalso
      rw [hf] at hΛ
      have hA0 : ((postMeasAlice P x y false * postMeasAlice P x y true).trace).re = 0 := by
        unfold fBB84StructureFn at hg0; linarith
      have hmulA : postMeasAlice P x y false * postMeasAlice P x y true = 0 :=
        (trace_mul_re_eq_zero_iff_of_posSemidef hρA0 hρA1).mp hA0
      obtain ⟨P₀, hP0_pos, h1P0_pos, hP0_sq, hP0A0, hP0_ann⟩ :=
        exists_supportProj_of_posSemidef hρA0
      have hP0A1 : P₀ * postMeasAlice P x y true = 0 := hP0_ann _ hmulA
      let S : Bool → Matrix P.M' P.M' ℂ := fun c => CFC.sqrt (ΛM'.effect c)
      have hS_pos : ∀ c, (S c).PosSemidef := fun c =>
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hS_sq : ∀ c, S c * S c = ΛM'.effect c := fun c =>
        CFC.sqrt_mul_sqrt_self _ (ΛM'.posSemidef c).nonneg
      let ω : Bool → Matrix Bool Bool ℂ := fun c =>
        Cslib.Quantum.partialTraceRight
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ S c)) * ρ *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ S c))ᴴ)
      let τ : Bool → Matrix Bool Bool ℂ := fun c =>
        Cslib.Quantum.partialTraceRight
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ (P₀ ⊗ₖ S c)) * ρ *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ (P₀ ⊗ₖ S c))ᴴ)
      have hpt : ∀ (c : Bool) (E : Matrix P.M P.M ℂ), E.IsHermitian →
          Cslib.Quantum.partialTraceRight
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ (E ⊗ₖ S c)) * ρ *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ (E ⊗ₖ S c))ᴴ) =
          Cslib.Quantum.partialTraceRight
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((E * E) ⊗ₖ ΛM'.effect c)) * ρ) := fun c E hE => by
        have hES : (E ⊗ₖ S c).IsHermitian := by
          rw [Matrix.IsHermitian, conjTranspose_kronecker, hE.eq, (hS_pos c).isHermitian.eq]
        rw [partialTraceRight_one_kronecker_conj ρ (E ⊗ₖ S c) hES, ← mul_kronecker_mul, hS_sq c]
      have hω_eq : ∀ c, ω c = Cslib.Quantum.partialTraceRight
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ ΛM'.effect c)) * ρ) :=
        fun c => by simpa only [Matrix.one_mul] using hpt c 1 Matrix.isHermitian_one
      have hτ_eq : ∀ c, τ c = Cslib.Quantum.partialTraceRight
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ (P₀ ⊗ₖ ΛM'.effect c)) * ρ) :=
        fun c => by simpa only [hP0_sq] using hpt c P₀ hP0_pos.isHermitian
      have hτ_pos : ∀ c, (τ c).PosSemidef := fun c =>
        posSemidef_partialTraceRight (hρ_dm.posSemidef.mul_mul_conjTranspose_same _)
      have hω_sub_τ_pos : ∀ c, (ω c - τ c).PosSemidef := fun c => by
        have h1P0_sq : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP0_sq]
          abel
        have heq : ω c - τ c =
            Cslib.Quantum.partialTraceRight
              (((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 - P₀) ⊗ₖ S c)) * ρ *
                ((1 : Matrix Bool Bool ℂ) ⊗ₖ ((1 - P₀) ⊗ₖ S c))ᴴ) := by
          rw [hω_eq c, hτ_eq c, hpt c (1 - P₀) h1P0_pos.isHermitian, h1P0_sq]
          ext r₁ r₂
          simp only [Matrix.sub_apply, Cslib.Quantum.partialTraceRight_apply, Matrix.mul_apply,
            kroneckerMap_apply, ← Finset.sum_sub_distrib]
          refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
        rw [heq]
        exact posSemidef_partialTraceRight (hρ_dm.posSemidef.mul_mul_conjTranspose_same _)
      have hω_tr_proj : ∀ (c : Bool) (A : Matrix Bool Bool ℂ),
          (A * ω c).trace =
            ((A ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ ΛM'.effect c)) * ρ).trace := fun c A => by
        rw [hω_eq c, trace_mul_partialTraceRight_one_kronecker]
      have hle_ω : ∀ c : Bool,
          ((bb84Proj true c ⊗ₖ (ΛM.effect c ⊗ₖ ΛM'.effect c)) * ρ).trace.re ≤
          (bb84Proj true c * ω c).trace.re := fun c => by
        rw [hω_tr_proj]
        have hdiff_pos : (bb84Proj true c ⊗ₖ
            ((1 - ΛM.effect c) ⊗ₖ ΛM'.effect c)).PosSemidef := by
          have h1M : (1 - ΛM.effect c).PosSemidef := by
            have hsum := ΛM.sum_effect
            rw [Fintype.sum_bool] at hsum
            cases c
            · have heq : 1 - ΛM.effect false = ΛM.effect true := by
                rw [← hsum]; abel
              rw [heq]; exact ΛM.posSemidef true
            · have heq : 1 - ΛM.effect true = ΛM.effect false := by
                rw [← hsum]; abel
              rw [heq]; exact ΛM.posSemidef false
          exact (bb84Proj_posSemidef true c).kronecker (h1M.kronecker (ΛM'.posSemidef c))
        have hnn := trace_mul_re_nonneg_of_posSemidef hdiff_pos hρ_dm.posSemidef
        have hsub : bb84Proj true c ⊗ₖ ((1 - ΛM.effect c) ⊗ₖ ΛM'.effect c) =
            (bb84Proj true c ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ ΛM'.effect c)) -
            (bb84Proj true c ⊗ₖ (ΛM.effect c ⊗ₖ ΛM'.effect c)) := by
          ext ⟨r₁, ⟨m₁, m₁'⟩⟩ ⟨r₂, ⟨m₂, m₂'⟩⟩
          simp only [kroneckerMap_apply, Matrix.sub_apply]
          ring
        rw [hsub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
        linarith
      have hsum_ω_ge : 1 ≤ ∑ c : Bool, (bb84Proj true c * ω c).trace.re :=
        le_trans hΛ (Finset.sum_le_sum fun c _ => hle_ω c)
      have hsum_ω_all : ∑ c : Bool, ((bb84Proj true c * ω c).trace.re +
          (bb84Proj true (!c) * ω c).trace.re) = 1 := by
        have hterm : ∀ c : Bool,
            (bb84Proj true c * ω c).trace + (bb84Proj true (!c) * ω c).trace =
            (ω c).trace := fun c => by
          rw [← Matrix.trace_add, ← Matrix.add_mul]
          have h1 : bb84Proj true c + bb84Proj true (!c) = 1 := by
            have hs := sum_bb84Proj true
            rw [Fintype.sum_bool] at hs
            cases c
            · simpa [add_comm] using hs
            · exact hs
          rw [h1, Matrix.one_mul]
        have hsum_re : ∑ c : Bool, ((bb84Proj true c * ω c).trace.re +
            (bb84Proj true (!c) * ω c).trace.re) = (∑ c : Bool, (ω c).trace).re := by
          rw [Complex.re_sum]
          refine sum_congr rfl fun c _ => by rw [← Complex.add_re, hterm c]
        rw [hsum_re]
        have hsum_ω : ∑ c : Bool, (ω c).trace = ρ.trace := by
          trans ∑ c : Bool, ((1 : Matrix Bool Bool ℂ) * ω c).trace
          · exact sum_congr rfl fun c _ => by rw [Matrix.one_mul]
          simp_rw [hω_tr_proj, ← Matrix.trace_sum, ← Matrix.sum_mul]
          have hsum_kr : ∑ c : Bool, ((1 : Matrix Bool Bool ℂ) ⊗ₖ
              ((1 : Matrix P.M P.M ℂ) ⊗ₖ ΛM'.effect c)) = 1 := by
            ext ⟨r₁, ⟨m₁, m₁'⟩⟩ ⟨r₂, ⟨m₂, m₂'⟩⟩
            simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, ← Finset.mul_sum]
            have hs := congrFun (congrFun ΛM'.sum_effect m₁') m₂'
            simp only [Matrix.sum_apply, Matrix.one_apply] at hs
            rw [hs]
            by_cases h1 : r₁ = r₂ <;> by_cases h2 : m₁ = m₂ <;> by_cases h3 : m₁' = m₂' <;>
              simp [h1, h2, h3]
          rw [hsum_kr, Matrix.one_mul]
        rw [hsum_ω, hρ_dm.trace_eq_one, Complex.one_re]
      have hω_perp_zero : ∀ c : Bool, (bb84Proj true (!c) * ω c).trace.re = 0 := by
        have hsum_perp : ∑ c : Bool, (bb84Proj true (!c) * ω c).trace.re ≤ 0 := by
          rw [Finset.sum_add_distrib] at hsum_ω_all
          linarith
        have hnn_perp : ∀ c : Bool, 0 ≤ (bb84Proj true (!c) * ω c).trace.re := fun c => by
          rw [hω_tr_proj]
          exact trace_mul_re_nonneg_of_posSemidef
            ((bb84Proj_posSemidef true (!c)).kronecker
              (Matrix.PosSemidef.one.kronecker (ΛM'.posSemidef c)))
            hρ_dm.posSemidef
        have heq0 : ∑ c : Bool, (bb84Proj true (!c) * ω c).trace.re = 0 :=
          le_antisymm hsum_perp (Finset.sum_nonneg fun c _ => hnn_perp c)
        intro c
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hnn_perp c').mp heq0 c
          (Finset.mem_univ c)
      -- By `τ c ≤ ω c`, `Tr(Π^{true, !c} * τ c).re = 0` for both `c : Bool`.
      have hτ_perp_zero : ∀ c : Bool, (bb84Proj true (!c) * τ c).trace.re = 0 := fun c => by
        have h1 : 0 ≤ (bb84Proj true (!c) * τ c).trace.re :=
          trace_mul_re_nonneg_of_posSemidef (bb84Proj_posSemidef true (!c)) (hτ_pos c)
        have h2 : 0 ≤ (bb84Proj true (!c) * (ω c - τ c)).trace.re :=
          trace_mul_re_nonneg_of_posSemidef (bb84Proj_posSemidef true (!c)) (hω_sub_τ_pos c)
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hω_perp_zero c] at h2
        linarith
      -- Compute `∑ c, (τ c b b) = Tr(P₀ * postMeasAlice P x y b)` for `b : Bool`.
      have hsum_τ_diag : ∀ b : Bool,
          ∑ c : Bool, (τ c) b b = (P₀ * postMeasAlice P x y b).trace := fun b => by
        have hτ_pt : ∀ c : Bool, (τ c) b b =
            ((single b b (1 : ℂ) ⊗ₖ (P₀ ⊗ₖ ΛM'.effect c)) * ρ).trace := fun c => by
          have hdiag : (τ c) b b = (single b b (1 : ℂ) * τ c).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, single_apply]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro r _ hr; simp [Ne.symm hr]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro r _ hr
              exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hdiag, hτ_eq c, trace_mul_partialTraceRight_one_kronecker]
        simp_rw [hτ_pt, ← Matrix.trace_sum, ← Matrix.sum_mul]
        have hsum_kr : ∑ c : Bool, (single b b (1 : ℂ) ⊗ₖ (P₀ ⊗ₖ ΛM'.effect c)) =
            single b b (1 : ℂ) ⊗ₖ (P₀ ⊗ₖ (1 : Matrix P.M' P.M' ℂ)) := by
          ext ⟨r₁, ⟨m₁, m₁'⟩⟩ ⟨r₂, ⟨m₂, m₂'⟩⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum]
          have hs := congrFun (congrFun ΛM'.sum_effect m₁') m₂'
          simp only [Matrix.sum_apply] at hs
          rw [hs]
        rw [hsum_kr]
        exact trace_single_kronecker_left_midState P x y b P₀
      -- For `b = true`, `∑ c, (τ c true true).re = (P₀ * ρA1).trace.re = 0`,
      -- so `(τ c true true).re = 0`.
      have hτ_tt_zero : ∀ c : Bool, (τ c true true).re = 0 := by
        have hsum := congrArg Complex.re (hsum_τ_diag true)
        rw [hP0A1, Matrix.trace_zero, Complex.zero_re, Complex.re_sum] at hsum
        have hnn : ∀ c : Bool, 0 ≤ (τ c true true).re := fun c =>
          (Complex.nonneg_iff.mp ((hτ_pos c).diag_nonneg (i := true))).1
        intro c
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hnn c').mp hsum c (Finset.mem_univ c)
      -- Hence each `τ c = (τ c false false) • single false false 1`.
      have hτ_ff_zero : ∀ c : Bool, (τ c false false).re = 0 := fun c => by
        have hform := posSemidef_bool_eq_single_of_diag_true_zero (hτ_pos c) (hτ_tt_zero c)
        have hperp := hτ_perp_zero c
        rw [hform, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hperp
        have htr_s : (bb84Proj true (!c) * single false false (1 : ℂ)).trace = (2 : ℂ)⁻¹ := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            single_apply, bb84Proj_true_apply_false_false]
        rw [htr_s] at hperp
        have hre_eq : (τ c false false * (2 : ℂ)⁻¹).re = (τ c false false).re / 2 := by
          simp [div_eq_mul_inv]
        rw [hre_eq] at hperp
        linarith
      -- Contradiction: `∑ c, (τ c false false).re = (P₀ * ρA0).trace.re = 1/2 ≠ 0`!
      have hsum0 := congrArg Complex.re (hsum_τ_diag false)
      rw [hP0A0, trace_postMeasAlice, Complex.re_sum] at hsum0
      have hzero : ∑ c : Bool, (τ c false false).re = 0 :=
        Finset.sum_eq_zero fun c _ => hτ_ff_zero c
      rw [hzero] at hsum0
      norm_num at hsum0
  · -- `f(x, y) = false → g(x, y) = 0`.
    intro hf
    rw [hf] at hΛ
    -- Bound each term by both Alice's and Bob's marginal probabilities.
    have hleA : ∀ b : Bool,
        ((bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * ρ).trace.re ≤
        (ΛM.effect b * postMeasAlice P x y b).trace.re := fun b => by
      rw [bb84Proj_false, ← trace_single_kronecker_left_midState]
      have h1M' : (1 - ΛM'.effect b).PosSemidef := by
        have hsum := ΛM'.sum_effect; rw [Fintype.sum_bool] at hsum
        cases b
        · rw [show 1 - ΛM'.effect false = ΛM'.effect true by rw [← hsum]; abel]
          exact ΛM'.posSemidef true
        · rw [show 1 - ΛM'.effect true = ΛM'.effect false by rw [← hsum]; abel]
          exact ΛM'.posSemidef false
      have hnn := trace_mul_re_nonneg_of_posSemidef
        ((bb84Proj_posSemidef false b).kronecker ((ΛM.posSemidef b).kronecker h1M'))
        hρ_dm.posSemidef
      have hsub : bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ (1 - ΛM'.effect b)) =
          (single b b (1 : ℂ) ⊗ₖ (ΛM.effect b ⊗ₖ (1 : Matrix P.M' P.M' ℂ))) -
          (single b b (1 : ℂ) ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) := by
        ext ⟨r₁, ⟨m₁, m₁'⟩⟩ ⟨r₂, ⟨m₂, m₂'⟩⟩
        simp only [bb84Proj_false, kroneckerMap_apply, Matrix.sub_apply]
        ring
      rw [hsub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
      linarith
    have hleB : ∀ b : Bool,
        ((bb84Proj false b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * ρ).trace.re ≤
        (ΛM'.effect b * postMeasBob P x y b).trace.re := fun b => by
      rw [bb84Proj_false, ← trace_single_kronecker_right_midState]
      have h1M : (1 - ΛM.effect b).PosSemidef := by
        have hsum := ΛM.sum_effect; rw [Fintype.sum_bool] at hsum
        cases b
        · rw [show 1 - ΛM.effect false = ΛM.effect true by rw [← hsum]; abel]
          exact ΛM.posSemidef true
        · rw [show 1 - ΛM.effect true = ΛM.effect false by rw [← hsum]; abel]
          exact ΛM.posSemidef false
      have hnn := trace_mul_re_nonneg_of_posSemidef
        ((bb84Proj_posSemidef false b).kronecker (h1M.kronecker (ΛM'.posSemidef b)))
        hρ_dm.posSemidef
      have hsub : bb84Proj false b ⊗ₖ ((1 - ΛM.effect b) ⊗ₖ ΛM'.effect b) =
          (single b b (1 : ℂ) ⊗ₖ ((1 : Matrix P.M P.M ℂ) ⊗ₖ ΛM'.effect b)) -
          (single b b (1 : ℂ) ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) := by
        ext ⟨r₁, ⟨m₁, m₁'⟩⟩ ⟨r₂, ⟨m₂, m₂'⟩⟩
        simp only [bb84Proj_false, kroneckerMap_apply, Matrix.sub_apply]
        ring
      rw [hsub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
      linarith
    have hsep : ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
        (Λ : POVM Bool κ) (σ₀ σ₁ : Matrix κ κ ℂ),
        σ₀.PosSemidef → σ₁.PosSemidef → σ₀.trace = (2 : ℂ)⁻¹ → σ₁.trace = (2 : ℂ)⁻¹ →
        1 ≤ (Λ.effect false * σ₀).trace.re + (Λ.effect true * σ₁).trace.re →
        (σ₀ * σ₁).trace.re = 0 := by
      intro κ _ _ Λ σ₀ σ₁ hσ0 hσ1 htr0 htr1 hsum_ge
      have hsum_eff : Λ.effect false + Λ.effect true = 1 := by
        simpa only [Fintype.sum_bool, add_comm] using Λ.sum_effect
      have h0_le : (Λ.effect false * σ₀).trace.re + (Λ.effect true * σ₀).trace.re = 1 / 2 := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_eff, Matrix.one_mul, htr0]
        norm_num
      have h1_le : (Λ.effect false * σ₁).trace.re + (Λ.effect true * σ₁).trace.re = 1 / 2 := by
        rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_eff, Matrix.one_mul, htr1]
        norm_num
      have hnn01 : 0 ≤ (Λ.effect true * σ₀).trace.re :=
        trace_mul_re_nonneg_of_posSemidef (Λ.posSemidef true) hσ0
      have hnn10 : 0 ≤ (Λ.effect false * σ₁).trace.re :=
        trace_mul_re_nonneg_of_posSemidef (Λ.posSemidef false) hσ1
      have h01 : (Λ.effect true * σ₀).trace.re = 0 := by linarith
      have h10 : (Λ.effect false * σ₁).trace.re = 0 := by linarith
      have hm01 : Λ.effect true * σ₀ = 0 :=
        (trace_mul_re_eq_zero_iff_of_posSemidef (Λ.posSemidef true) hσ0).mp h01
      have hm10 : Λ.effect false * σ₁ = 0 :=
        (trace_mul_re_eq_zero_iff_of_posSemidef (Λ.posSemidef false) hσ1).mp h10
      have hm00 : Λ.effect false * σ₀ = σ₀ := by
        have h : (Λ.effect false + Λ.effect true) * σ₀ = σ₀ := by rw [hsum_eff, Matrix.one_mul]
        rw [Matrix.add_mul, hm01, add_zero] at h
        exact h
      have hσ0_mul_eff : σ₀ * Λ.effect false = σ₀ := by
        have h := congrArg Matrix.conjTranspose hm00
        rw [conjTranspose_mul, hσ0.isHermitian.eq, (Λ.posSemidef false).isHermitian.eq] at h
        exact h
      have hprod0 : σ₀ * σ₁ = 0 := by
        calc
          σ₀ * σ₁ = (σ₀ * Λ.effect false) * σ₁ := by rw [hσ0_mul_eff]
          _ = σ₀ * (Λ.effect false * σ₁) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hm10, Matrix.mul_zero]
      rw [hprod0, Matrix.trace_zero, Complex.zero_re]
    have hsumA : 1 ≤ (ΛM.effect false * postMeasAlice P x y false).trace.re +
        (ΛM.effect true * postMeasAlice P x y true).trace.re := by
      have h := le_trans hΛ (Finset.sum_le_sum fun b _ => hleA b)
      rw [Fintype.sum_bool] at h
      linarith
    have hsumB : 1 ≤ (ΛM'.effect false * postMeasBob P x y false).trace.re +
        (ΛM'.effect true * postMeasBob P x y true).trace.re := by
      have h := le_trans hΛ (Finset.sum_le_sum fun b _ => hleB b)
      rw [Fintype.sum_bool] at h
      linarith
    unfold fBB84StructureFn
    rw [hsep ΛM _ _ hρA0 hρA1 (trace_postMeasAlice P x y false)
        (trace_postMeasAlice P x y true) hsumA,
      hsep ΛM' _ _ hρB0 hρB1 (trace_postMeasBob P x y false)
        (trace_postMeasBob P x y true) hsumB,
      add_zero]

/-- **Lemma 10**: an `f`-BB84 protocol whose resource state has Schmidt rank `d_E` has a
structure function `g(x, y) = ∑_{i : Fin (2 * d_E^4)} f_i(x) * f'_i(y)` with real-valued factors. -/
theorem fBB84StructureFn_eq_sum_prod {X Y : Type*} (P : NLQCProtocol X Y Bool) :
    ∃ (fA : Fin (2 * P.resourceSchmidtRank ^ 4) → X → ℝ)
      (fB : Fin (2 * P.resourceSchmidtRank ^ 4) → Y → ℝ),
      ∀ x y, fBB84StructureFn P x y = ∑ i, fA i x * fB i y := by
  set d := P.resourceSchmidtRank
  have factorHalf : ∀ (Q : NLQCProtocol X Y Bool),
      Q.resourceSchmidtRank = d →
      ∃ (gA : Fin (d ^ 4) → X → ℝ) (gB : Fin (d ^ 4) → Y → ℝ),
        ∀ x y, ((postMeasBob Q x y false * postMeasBob Q x y true).trace).re =
          ∑ i : Fin (d ^ 4), gA i x * gB i y := by
    intro Q hQd
    have hQd' : schmidtRank Q.resource = d := by rw [← Q.resourceSchmidtRank_eq, hQd]
    obtain ⟨sQ, HLQ, HRQ, hHLQ, hHRQ, hdecQ⟩ := exists_hermitian_tensor_decomp Q.resource
    let A (x : X) (α : Fin (schmidtRank Q.resource ^ 2)) :
        Matrix (Bool × Q.M₀') (Bool × Q.M₀') ℂ :=
      ((Q.aliceToBob x).idTensor Bool).apply
        (reindex (Equiv.prodAssoc Bool Bool Q.L) (Equiv.prodAssoc Bool Bool Q.L)
          (pureState (maxEntangled Bool) ⊗ₖ HLQ α))
    let B (y : Y) (α : Fin (schmidtRank Q.resource ^ 2)) : Matrix Q.M₁' Q.M₁' ℂ :=
      (Q.bobToBob y).apply (HRQ α)
    have hA_herm : ∀ x α, (A x α).IsHermitian := fun x α => by
      refine ((Q.aliceToBob x).idTensor Bool).isHermitian_apply ?_
      have hkr : (pureState (maxEntangled Bool) ⊗ₖ HLQ α).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_kronecker,
          (posSemidef_pureState _).isHermitian.eq, (hHLQ α).eq]
      rw [Matrix.IsHermitian, reindex_apply, conjTranspose_submatrix, hkr.eq]
    have hB_herm : ∀ y α, (B y α).IsHermitian := fun y α =>
      (Q.bobToBob y).isHermitian_apply (hHRQ α)
    let e4 : Fin (d ^ 4) ≃
        Fin (schmidtRank Q.resource ^ 2) × Fin (schmidtRank Q.resource ^ 2) :=
      (finCongr (by rw [hQd']; ring : d ^ 4 =
        schmidtRank Q.resource ^ 2 * schmidtRank Q.resource ^ 2)).trans finProdFinEquiv.symm
    let gA : Fin (d ^ 4) → X → ℝ := fun i x =>
      let p := e4 i
      sQ p.1 * sQ p.2 *
        ((postMeasBlock (A x p.1) false * postMeasBlock (A x p.2) true).trace).re
    let gB : Fin (d ^ 4) → Y → ℝ := fun i y =>
      let p := e4 i
      ((B y p.1 * B y p.2).trace).re
    refine ⟨gA, gB, fun x y => ?_⟩
    have hρ := midStateBob_of_hermitian_decomp Q x y sQ HLQ HRQ hdecQ
    dsimp only at hρ
    have hpm : ∀ b : Bool, postMeasBob Q x y b =
        ∑ α : Fin (schmidtRank Q.resource ^ 2),
          (sQ α : ℂ) • (postMeasBlock (A x α) b ⊗ₖ B y α) := fun b => by
      ext ⟨m₀', m₁'⟩ ⟨n₀', n₁'⟩
      simp only [postMeasBob, postMeasBlock, of_apply, hρ, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, reindex_apply, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply]
      rfl
    rw [hpm false, hpm true, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    have hrhs : ∑ i : Fin (d ^ 4), gA i x * gB i y =
        ∑ α : Fin (schmidtRank Q.resource ^ 2), ∑ β : Fin (schmidtRank Q.resource ^ 2),
          (sQ α * sQ β *
            ((postMeasBlock (A x α) false * postMeasBlock (A x β) true).trace).re) *
            ((B y α * B y β).trace).re :=
      (e4.sum_comp (fun p =>
        (sQ p.1 * sQ p.2 *
          ((postMeasBlock (A x p.1) false * postMeasBlock (A x p.2) true).trace).re) *
          ((B y p.1 * B y p.2).trace).re)).trans (Fintype.sum_prod_type _)
    rw [hrhs]
    refine sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← mul_kronecker_mul, Matrix.trace_kronecker]
    rw [trace_mul_eq_ofReal_re_of_isHermitian
        (postMeasBlock_isHermitian (hA_herm x α) false)
        (postMeasBlock_isHermitian (hA_herm x β) true),
      trace_mul_eq_ofReal_re_of_isHermitian (hB_herm y α) (hB_herm y β)]
    norm_cast
    ring
  obtain ⟨gA₁, gB₁, h1⟩ := factorHalf P.swapOutputs P.resourceSchmidtRank_swapOutputs
  obtain ⟨gA₂, gB₂, h2⟩ := factorHalf P rfl
  let e2 : Fin (2 * d ^ 4) ≃ Fin 2 × Fin (d ^ 4) := finProdFinEquiv.symm
  let fA : Fin (2 * d ^ 4) → X → ℝ := fun i x =>
    if (e2 i).1 = 0 then gA₁ (e2 i).2 x else gA₂ (e2 i).2 x
  let fB : Fin (2 * d ^ 4) → Y → ℝ := fun i y =>
    if (e2 i).1 = 0 then gB₁ (e2 i).2 y else gB₂ (e2 i).2 y
  refine ⟨fA, fB, fun x y => ?_⟩
  have htr_sw :
      (postMeasAlice P x y false * postMeasAlice P x y true).trace =
      (postMeasBob P.swapOutputs x y false * postMeasBob P.swapOutputs x y true).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, postMeasAlice, postMeasBob,
      postMeasBlock, of_apply]
    refine sum_congr rfl fun m₁ _ => sum_congr rfl fun m₂ _ => ?_
    rw [P.midStateBob_swapOutputs]
    rfl
  unfold fBB84StructureFn
  rw [htr_sw, h1 x y, h2 x y]
  have hrhs : ∑ i : Fin (2 * d ^ 4), fA i x * fB i y =
      ∑ j : Fin 2, ∑ k : Fin (d ^ 4),
        (if j = 0 then gA₁ k x else gA₂ k x) * (if j = 0 then gB₁ k y else gB₂ k y) :=
    (e2.sum_comp (fun p =>
      (if p.1 = 0 then gA₁ p.2 x else gA₂ p.2 x) *
        (if p.1 = 0 then gB₁ p.2 y else gB₂ p.2 y))).trans (Fintype.sum_prod_type _)
  rw [hrhs, Fin.sum_univ_two]
  simp

/-- Matrix rank of the `f`-BB84 structure matrix is at most `2 * d_E ^ 4`. -/
theorem rank_fBB84StructureFn_le {X Y : Type*} [Fintype Y] (P : NLQCProtocol X Y Bool) :
    (Matrix.of (fBB84StructureFn P)).rank ≤ 2 * P.resourceSchmidtRank ^ 4 := by
  obtain ⟨fA, fB, hfact⟩ := fBB84StructureFn_eq_sum_prod P
  let A : Matrix X (Fin (2 * P.resourceSchmidtRank ^ 4)) ℝ := Matrix.of fun x i => fA i x
  let B : Matrix (Fin (2 * P.resourceSchmidtRank ^ 4)) Y ℝ := Matrix.of fun i y => fB i y
  have hmul : Matrix.of (fBB84StructureFn P) = A * B := by
    ext x y
    simpa only [Matrix.mul_apply, A, B, of_apply] using hfact x y
  rw [hmul]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- Per-protocol rank lower bound (`eq:fBB84bound`) for any perfectly correct `f`-BB84 protocol:
`log₂ d_E ≥ (1/4) (log₂ (minZeroPatternRank f) - 1)`. -/
theorem entanglementCost_ge_quarter_log_rank_fBB84 {X Y : Type*} [Fintype Y]
    {P : NLQCProtocol X Y Bool} {f : X × Y → Bool}
    (hP : IsFBB84Correct P f 0) (hrpos : 0 < minZeroPatternRank f) :
    (1 / 4 : ℝ) * (Real.logb 2 (minZeroPatternRank f : ℝ) - 1) ≤ P.entanglementCost := by
  have hmatch : MatchesZeroPattern (Matrix.of (fBB84StructureFn P)) f :=
    fBB84StructureFn_eq_zero_iff hP
  have hrank : minZeroPatternRank f ≤ 2 * P.resourceSchmidtRank ^ 4 :=
    le_trans (minZeroPatternRank_le_of_matches hmatch) (rank_fBB84StructureFn_le P)
  have hr_pos : (0 : ℝ) < minZeroPatternRank f := Nat.cast_pos.mpr hrpos
  have hd_pos : (0 : ℝ) < P.resourceSchmidtRank := Nat.cast_pos.mpr P.resourceSchmidtRank_pos
  have hlog : Real.logb 2 (minZeroPatternRank f : ℝ) ≤
      Real.logb 2 (2 * (P.resourceSchmidtRank : ℝ) ^ 4) := by
    refine Real.logb_le_logb_of_le one_lt_two hr_pos ?_
    exact_mod_cast hrank
  rw [Real.logb_mul two_ne_zero (pow_pos hd_pos 4).ne', Real.logb_self_eq_one one_lt_two,
    Real.logb_pow] at hlog
  push_cast at hlog
  rw [P.entanglementCost_eq]
  linarith

/-- **Equation `eq:fBB84bound`**: `pFBB84(f) ≥ (1/4) (log₂ (rank g|_f) - 1)`. -/
theorem fBB84CostPerfect_ge_quarter_log_rank {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) (hrpos : 0 < minZeroPatternRank f) :
    (1 / 4 : ℝ) * (Real.logb 2 (minZeroPatternRank f : ℝ) - 1) ≤ fBB84CostPerfect f := by
  rw [fBB84CostPerfect_eq, fBB84Cost_eq_sInf]
  obtain ⟨P₀, hP₀⟩ := exists_fBB84Correct_zero f
  refine le_csInf ⟨P₀.entanglementCost, P₀, hP₀, rfl⟩ ?_
  rintro c ⟨P, hP, rfl⟩
  exact entanglementCost_ge_quarter_log_rank_fBB84 hP hrpos

/-- Dual **Equation `eq:fBB84bound`** (via Hadamard-input symmetry):
`pFBB84(f) ≥ (1/4) (log₂ (rank g|_{¬f}) - 1)`. -/
theorem fBB84CostPerfect_ge_quarter_log_rank_neg {X Y : Type} [Finite X] [Fintype Y]
    (f : X × Y → Bool) (hrpos : 0 < minZeroPatternRank (fun p => !(f p))) :
    (1 / 4 : ℝ) * (Real.logb 2 (minZeroPatternRank (fun p => !(f p)) : ℝ) - 1) ≤
      fBB84CostPerfect f := by
  rw [fBB84CostPerfect_eq, ← fBB84Cost_not f 0, ← fBB84CostPerfect_eq]
  exact fBB84CostPerfect_ge_quarter_log_rank (fun p => !(f p)) hrpos

end FBB84RankBounds

end Papers.arxiv_2402_18647
