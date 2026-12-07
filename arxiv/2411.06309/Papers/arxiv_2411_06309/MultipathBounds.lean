module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06309.Multipath
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Binary Expansion, Spectral-Norm Upper Bounds, and Unitary Tightness in Multipath Channels

This module formalizes the multipath channel-gain upper bounds and tightness results from
Sections VII-A, VII-B, and VIII-B of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v2`) under
standard Lean axioms: the `2^L`-term binary expansion of the physics-compliant channel, segmented
submultiplicative spectral-norm upper bounds (`W = 0`, `W = 1`, general `W ≥ 2`, and `L = 2`), the
widely used multi-hop upper bound, and its exact attainment by unitary BD-RIS architectures.

## Main declarations

* `Papers.arxiv_2411_06309.hammingWeight`, `Papers.arxiv_2411_06309.channelBinaryTerm`,
  `Papers.arxiv_2411_06309.card_binaryIndicators`,
  `Papers.arxiv_2411_06309.channelPhysics_eq_sum_binaryTerms`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_sq_le_sum_binaryTerms_sq`: `2^L`-term
  binary decomposition and triangle-inequality upper bound.
* `Papers.arxiv_2411_06309.hopChainProd`, `Papers.arxiv_2411_06309.binarySegmentBound`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelBinaryTerm_le_binarySegmentBound`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_sq_le_sum_segmentBounds_sq`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelPhysics_two_ris_sq_le`: segmented submultiplicative
  upper bounds (`W = 0`, `W = 1`, `W ≥ 2`, and `L = 2`).
* `Papers.arxiv_2411_06309.l2_opNorm_channelWidelyUsed_sq_le`,
  `Papers.arxiv_2411_06309.l2_opNorm_channelWidelyUsed_two_ris_sq_le`,
  `Papers.arxiv_2411_06309.exists_unitary_channelWidelyUsed_sq_eq`: widely used multi-hop
  spectral-norm upper bound and exact attainment by unitary BD-RIS matrices.

## Source correspondence

* `main.tex`: `\label{eq:UB1}`, and Section VIII-B tightness of
  `\eqref{eq:UBprime}`.

## Formalization Notes

None in the mathematical claims formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-! ### `2^L`-Term Binary Expansion and Segmented Upper Bounds -/

section BinaryExpansionAndBounds

variable {N_T N_R L N_I : ℕ}

/-- Hamming weight `W(b)` of a binary indicator `b : Fin L → Bool` (active `Θ_ℓ` count). -/
def hammingWeight (b : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin L ↦ b ℓ = true).card

lemma hammingWeight_def (b : Fin L → Bool) :
    hammingWeight b = (Finset.univ.filter fun ℓ : Fin L ↦ b ℓ = true).card := by rfl

lemma hammingWeight_le (b : Fin L → Bool) : hammingWeight b ≤ L := by
  rw [hammingWeight_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Single binary-expansion summand `H^{(b)}` of the physics-compliant channel `H`:
`(-1)^{L - W(b)} H_{RI,L} Θ_L^{b_L} (∏_{p=L-2}^{0} H_{p+1,p} Θ_p^{b_p}) H_{IT,1}`. -/
noncomputable def channelBinaryTerm (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (b : Fin L → Bool) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  ((-1 : ℂ) ^ (L - hammingWeight b)) •
    (H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
      descProd (fun p ↦ if hp : p < L - 1 then
        H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1) 0 (L - 1) *
      H_IT_1)

lemma channelBinaryTerm_def (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (b : Fin L → Bool) :
    channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ b = ((-1 : ℂ) ^ (L - hammingWeight b)) •
      (H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
        descProd (fun p ↦ if hp : p < L - 1 then
          H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1) 0 (L - 1) *
        H_IT_1) := by rfl

/-- Exact number of summands in the binary expansion is `2^L`. -/
theorem card_binaryIndicators (L : ℕ) : Fintype.card (Fin L → Bool) = 2 ^ L := by simp

private lemma hammingWeight_snoc {m : ℕ} (b : Fin m → Bool) (c : Bool) :
    hammingWeight (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Bool) b c) =
      hammingWeight b + if c then 1 else 0 := by
  rw [hammingWeight_def, hammingWeight_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma descProd_sub_one_eq_sum_bool {n : ℕ} (H Θ : ℕ → Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    descProd (fun p ↦ H p * (Θ p - 1)) 0 m = ∑ b : Fin m → Bool,
      ((-1 : ℂ) ^ (m - hammingWeight b)) • descProd (fun p ↦ if hp : p < m then
        H p * (if b ⟨p, hp⟩ then Θ p else 1) else 1) 0 m := by
  induction m with
  | zero => simp [hammingWeight_def]
  | succ m ih =>
    rw [descProd_succ_left, Nat.zero_add, ih,
      show H m * (Θ m - 1) = H m * Θ m + (-1 : ℂ) • (H m * (1 : Matrix (Fin n) (Fin n) ℂ)) by
        rw [Matrix.mul_sub, Matrix.mul_one, neg_one_smul, sub_eq_add_neg],
      Matrix.add_mul, Matrix.mul_sum, Matrix.mul_sum]
    let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    have hcongr_low (c : Bool) (b : Fin m → Bool) :
        descProd (fun k ↦ if hk : k < m + 1 then
          H k * (if e (c, b) ⟨k, hk⟩ then Θ k else 1) else 1) 0 m =
        descProd (fun k ↦ if hk : k < m then H k * (if b ⟨k, hk⟩ then Θ k else 1) else 1) 0 m :=
      descProd_congr fun k _ hk ↦ by
        have hk1 : k < m := by omega
        have hk2 : k < m + 1 := by omega
        have hfin : (⟨k, hk2⟩ : Fin (m + 1)) = (⟨k, hk1⟩ : Fin m).castSucc := rfl
        simp only [e, Fin.snocEquiv_apply, hk1, hk2, hfin, Fin.snoc_castSucc, ↓reduceDIte]
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
    · have hw : hammingWeight (e (true, b)) = hammingWeight b + 1 := by
        simpa [e, Fin.snocEquiv_apply] using hammingWeight_snoc b true
      rw [show m + 1 - hammingWeight (e (true, b)) = m - hammingWeight b by
        have := hammingWeight_le b; omega, descProd_succ_left, Nat.zero_add, hcongr_low true b]
      simp only [e, Fin.snocEquiv_apply, hlast, Fin.snoc_last, ↓reduceDIte, ↓reduceIte,
        Matrix.mul_smul, Nat.lt_succ_self]
    · have hw : hammingWeight (e (false, b)) = hammingWeight b := by
        simpa [e, Fin.snocEquiv_apply] using hammingWeight_snoc b false
      rw [show m + 1 - hammingWeight (e (false, b)) = (m - hammingWeight b) + 1 by
        have := hammingWeight_le b; omega, descProd_succ_left, Nat.zero_add, hcongr_low false b]
      simp only [e, Fin.snocEquiv_apply, hlast, Fin.snoc_last, Bool.false_eq_true, ↓reduceDIte,
        ↓reduceIte, Nat.lt_succ_self]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']

/-- Exact `2^L`-term binary expansion of the physics-compliant multi-hop channel `H`:
`H = ∑_{b ∈ {0,1}^L} H^{(b)}`. -/
theorem channelPhysics_eq_sum_binaryTerms (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysics hL H_RI_L H_hop H_IT_1 Θ =
      ∑ b : Fin L → Bool, channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  let H : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun p ↦ if hp : p < m then H_hop ⟨p, hp⟩ else 1
  let Θ' : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun p ↦ if hp : p < m + 1 then Θ ⟨p, hp⟩ else 1
  rw [channelPhysics_def, show descProd (fun p ↦ if hp : p < m + 1 - 1 then
      H_hop ⟨p, hp⟩ * (Θ ⟨p, by omega⟩ - 1) else 1) 0 (m + 1 - 1) =
      descProd (fun p ↦ H p * (Θ' p - 1)) 0 m by
    simp only [Nat.add_sub_cancel]; exact descProd_congr fun p _ hp ↦ by
      simp only [H, Θ', show p < m by omega, show p < m + 1 by omega, ↓reduceDIte],
    descProd_sub_one_eq_sum_bool H Θ' m,
    show H_RI_L * (Θ ⟨m + 1 - 1, by omega⟩ - 1) =
      H_RI_L * Θ ⟨m, Nat.lt_succ_self m⟩ + (-1 : ℂ) • (H_RI_L * (1 : Matrix (Fin N_I) (Fin N_I) ℂ))
      by simp only [Nat.add_sub_cancel]; rw [Matrix.mul_sub, Matrix.mul_one, neg_one_smul,
        sub_eq_add_neg],
    Matrix.add_mul, Matrix.add_mul, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
  have hdesc_snoc (c : Bool) (b : Fin m → Bool) :
      descProd (fun p ↦ if hp : p < m then H p * (if b ⟨p, hp⟩ then Θ' p else 1) else 1) 0 m =
      descProd (fun p ↦ if hp : p < m.succ - 1 then
        H_hop ⟨p, hp⟩ * (if e (c, b) ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1)
        0 (m.succ - 1) := by
    simp only [Nat.succ_sub_one]; exact descProd_congr fun p _ hp ↦ by
      have hp1 : p < m := by omega
      have hp2 : p < m + 1 := by omega
      have hfin : (⟨p, hp2⟩ : Fin (m + 1)) = (⟨p, hp1⟩ : Fin m).castSucc := rfl
      simp only [e, Fin.snocEquiv_apply, H, Θ', hp1, hp2, hfin, Fin.snoc_castSucc, ↓reduceDIte]
  have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
  have hfin_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
  · rw [channelBinaryTerm_def]
    have hw : hammingWeight (e (true, b)) = hammingWeight b + 1 := by
      simpa [e, Fin.snocEquiv_apply] using hammingWeight_snoc b true
    rw [show m + 1 - hammingWeight (e (true, b)) = m - hammingWeight b by
      have := hammingWeight_le b; omega, hlast,
      show (e (true, b)) (Fin.last m) = true by simp [e, Fin.snocEquiv_apply]]
    simp only [↓reduceIte]; rw [hdesc_snoc true b, ← hfin_last]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  · rw [channelBinaryTerm_def]
    have hw : hammingWeight (e (false, b)) = hammingWeight b := by
      simpa [e, Fin.snocEquiv_apply] using hammingWeight_snoc b false
    rw [show m + 1 - hammingWeight (e (false, b)) = (m - hammingWeight b) + 1 by
      have := hammingWeight_le b; omega, hlast,
      show (e (false, b)) (Fin.last m) = false by simp [e, Fin.snocEquiv_apply]]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdesc_snoc false b, Matrix.mul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rw [← pow_succ]

/-- Triangle-inequality upper bound on the physics-compliant channel gain:
`‖H‖^2 ≤ (∑_{b ∈ {0,1}^L} ‖H^{(b)}‖)^2`. -/
theorem l2_opNorm_channelPhysics_sq_le_sum_binaryTerms_sq (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
      (∑ b : Fin L → Bool, ‖channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ b‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (by
    rw [channelPhysics_eq_sum_binaryTerms hL H_RI_L H_hop H_IT_1 Θ]; exact norm_sum_le _ _) 2

/-- Contiguous hop-chain product `H_{hi, hi-1} ⋯ H_{lo+1, lo}` over `lo ≤ p < hi`. -/
noncomputable def hopChainProd (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (lo hi : ℕ) : Matrix (Fin N_I) (Fin N_I) ℂ :=
  descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ else 1) lo (hi - lo)

lemma hopChainProd_def (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (lo hi : ℕ) :
    hopChainProd H_hop lo hi =
      descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ else 1) lo (hi - lo) := by rfl

/-- Auxiliary recursion for `binarySegmentBoundList` over active RIS indices. -/
noncomputable def binarySegmentBoundGo (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (prev : Fin L) :
    List (Fin L) → ℝ → ℝ
  | [], acc => ‖H_RI_L * hopChainProd H_hop prev.1 (L - 1)‖ * acc
  | y :: ys, acc => binarySegmentBoundGo H_RI_L H_hop y ys (‖hopChainProd H_hop prev.1 y.1‖ * acc)

/-- Segmented submultiplicative upper bound for `H^{(b)}` given an increasing list of active RIS
indices (`[]` gives the full product; `u :: xs` splits along the list). -/
noncomputable def binarySegmentBoundList (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) : List (Fin L) → ℝ
  | [] => ‖H_RI_L * hopChainProd H_hop 0 (L - 1) * H_IT_1‖
  | u :: xs => binarySegmentBoundGo H_RI_L H_hop u xs ‖hopChainProd H_hop 0 u.1 * H_IT_1‖

/-- Segmented submultiplicative upper bound for `H^{(b)}`, splitting the hop chain at every active
RIS index `u_1 < u_2 < ⋯ < u_W` where `b u_k = true`. -/
noncomputable def binarySegmentBound (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (b : Fin L → Bool) : ℝ :=
  binarySegmentBoundList H_RI_L H_hop H_IT_1 ((List.finRange L).filter fun ℓ ↦ b ℓ)

lemma binarySegmentBound_def (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (b : Fin L → Bool) :
    binarySegmentBound H_RI_L H_hop H_IT_1 b =
      binarySegmentBoundList H_RI_L H_hop H_IT_1 ((List.finRange L).filter fun ℓ ↦ b ℓ) := by rfl

private lemma binarySegmentBoundGo_prod {W : ℕ} (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (u₀ : Fin L) (us : Fin W → Fin L) (acc : ℝ) :
    binarySegmentBoundGo H_RI_L H_hop u₀ (List.ofFn us) acc =
      ‖H_RI_L * hopChainProd H_hop ((Fin.cons (α := fun _ ↦ Fin L) u₀ us) (Fin.last W)).1
          (L - 1)‖ *
        (∏ w : Fin W, ‖hopChainProd H_hop
          ((Fin.cons (α := fun _ ↦ Fin L) u₀ us) w.castSucc).1
          ((Fin.cons (α := fun _ ↦ Fin L) u₀ us) w.succ).1‖) * acc := by
  induction W generalizing u₀ acc with
  | zero => simp [List.ofFn_zero, binarySegmentBoundGo, Fin.last]
  | succ W ih =>
    rw [List.ofFn_succ, binarySegmentBoundGo, ih (us 0) (fun i ↦ us i.succ)]
    simp only [Fin.prod_univ_succ, Fin.cons_succ]
    have hlast : Fin.cons (α := fun _ ↦ Fin L) u₀ us (Fin.last (W + 1)) =
        Fin.cons (α := fun _ ↦ Fin L) (us 0) (fun i ↦ us i.succ) (Fin.last W) := by
      cases W with
      | zero => simp [Fin.last]
      | succ W' => rw [Fin.cons_last, Fin.cons_last, Fin.succ_last]
    have hsucc : ∀ i : Fin W, Fin.cons (α := fun _ ↦ Fin L) u₀ us i.succ.castSucc =
        Fin.cons (α := fun _ ↦ Fin L) (us 0) (fun j ↦ us j.succ) i.castSucc := fun i ↦ by
      cases W with
      | zero => exact Fin.elim0 i
      | succ W' =>
        rw [Fin.castSucc_succ, Fin.cons_succ]
        cases i using Fin.cases <;> simp [Fin.castSucc_zero, Fin.castSucc_succ]
    rw [hlast, Fin.castSucc_zero, Fin.cons_zero]; simp_rw [hsucc]; ring

/-- Closed-form product expression for `binarySegmentBound` in terms of any strictly increasing
indexing `u : Fin W → Fin L` of `{ℓ | b ℓ = true}` (`W ≥ 1`). -/
theorem binarySegmentBound_of_strictMono {W : ℕ} (hW : 1 ≤ W)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (b : Fin L → Bool) (u : Fin W → Fin L)
    (hu_mono : StrictMono u) (hu_mem : ∀ ℓ : Fin L, b ℓ = true ↔ ℓ ∈ Set.range u) :
    binarySegmentBound H_RI_L H_hop H_IT_1 b =
      ‖H_RI_L * hopChainProd H_hop (u ⟨W - 1, by omega⟩).1 (L - 1)‖ *
        (∏ w : Fin (W - 1), ‖hopChainProd H_hop (u ⟨w.1, by omega⟩).1
          (u ⟨w.1 + 1, by omega⟩).1‖) *
        ‖hopChainProd H_hop 0 (u ⟨0, hW⟩).1 * H_IT_1‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hW
  have hperm : ((List.finRange L).filter fun ℓ ↦ b ℓ).Perm (List.ofFn u) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange L).filter _)
      (List.nodup_ofFn.mpr hu_mono.injective)]
    intro a; simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_ofFn]
    exact hu_mem a
  have hlist_eq : (List.finRange L).filter (fun ℓ ↦ b ℓ) = List.ofFn u :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd h1 (not_lt.mpr (le_of_lt h2)))
      ((List.pairwise_lt_finRange L).filter _) (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
        simp only [List.getElem_ofFn]; exact hu_mono (Fin.mk_lt_mk.mpr hij))
  rw [binarySegmentBound_def, hlist_eq, List.ofFn_succ, binarySegmentBoundList,
    binarySegmentBoundGo_prod]
  have hcons_eq : ∀ i : Fin (k + 1),
      Fin.cons (α := fun _ ↦ Fin L) (u 0) (fun j : Fin k ↦ u j.succ) i = u i :=
    Fin.cases rfl (fun _ ↦ rfl)
  have hlast_eq : Fin.cons (α := fun _ ↦ Fin L) (u 0) (fun j : Fin k ↦ u j.succ) (Fin.last k) =
      u ⟨k + 1 - 1, by omega⟩ := by rw [hcons_eq]; rfl
  have hprod_eq :
      (∏ w : Fin k, ‖hopChainProd H_hop
        ((Fin.cons (α := fun _ ↦ Fin L) (u 0) (fun j : Fin k ↦ u j.succ)) w.castSucc).1
        ((Fin.cons (α := fun _ ↦ Fin L) (u 0) (fun j : Fin k ↦ u j.succ)) w.succ).1‖) =
      ∏ w : Fin (k + 1 - 1),
        ‖hopChainProd H_hop (u ⟨w.1, by omega⟩).1 (u ⟨w.1 + 1, by omega⟩).1‖ :=
    Finset.prod_bij (fun w _ ↦ ⟨w.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (congrArg Fin.val hab))
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun w _ ↦ by
        rw [hcons_eq w.castSucc, hcons_eq w.succ]; rfl
  rw [hlast_eq, hprod_eq]; rfl

/-- Exact identity for the `W = 0` binary term (`b = fun _ ↦ false`):
`‖H^{(0)}‖ = ‖H_{RI,L} H_{L,L-1} ⋯ H_{2,1} H_{IT,1}‖`. -/
theorem l2_opNorm_channelBinaryTerm_false (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    ‖channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ (fun _ ↦ false)‖ =
      ‖H_RI_L * hopChainProd H_hop 0 (L - 1) * H_IT_1‖ := by
  rw [channelBinaryTerm_def, hopChainProd_def, norm_smul,
    show ‖(-1 : ℂ) ^ (L - hammingWeight fun _ : Fin L ↦ false)‖ = 1 by simp [norm_pow], one_mul]
  congr 2; simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, Nat.sub_zero]

/-- Specialization of `binarySegmentBound` at `b = fun _ ↦ false` (`W = 0`). -/
theorem binarySegmentBound_false (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) :
    binarySegmentBound H_RI_L H_hop H_IT_1 (fun _ ↦ false) =
      ‖H_RI_L * hopChainProd H_hop 0 (L - 1) * H_IT_1‖ := by
  rw [binarySegmentBound_def, show ((List.finRange L).filter fun _ : Fin L ↦ false) = [] from
    List.filter_eq_nil_iff.mpr fun _ _ ↦ by simp]; rfl

/-- Specialization of `binarySegmentBound` at a single active RIS `u : Fin L` (`W = 1`). -/
theorem binarySegmentBound_single (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (u : Fin L) : binarySegmentBound H_RI_L H_hop H_IT_1 (fun ℓ ↦ decide (ℓ = u)) =
      ‖H_RI_L * hopChainProd H_hop u.1 (L - 1)‖ * ‖hopChainProd H_hop 0 u.1 * H_IT_1‖ := by
  simpa using binarySegmentBound_of_strictMono (by decide : 1 ≤ 1) H_RI_L H_hop H_IT_1
    (fun ℓ ↦ decide (ℓ = u)) (fun _ ↦ u) (fun a b hab ↦ absurd hab (by omega)) (fun ℓ ↦ by simp)

private lemma descProd_binary_eq_hopChainProd
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (b : Fin L → Bool) {lo hi : ℕ} (hhi : hi ≤ L - 1)
    (hfalse : ∀ (k : ℕ) (hk : k < L), lo ≤ k → k < hi → b ⟨k, hk⟩ = false) :
    descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1) lo (hi - lo) =
      hopChainProd H_hop lo hi := by
  rw [hopChainProd_def]; refine descProd_congr fun k hklo hkhi ↦ ?_
  simp only [show k < L - 1 by omega, hfalse k (by omega) hklo (by omega), Bool.false_eq_true,
    ↓reduceIte, ↓reduceDIte, Matrix.mul_one]

private lemma filter_finRange_head_false (b : Fin L → Bool) {u : Fin L} {xs : List (Fin L)}
    (h : (List.finRange L).filter (fun ℓ ↦ b ℓ) = u :: xs) {p : ℕ} (hp : p < u.1) :
    b ⟨p, lt_trans hp u.2⟩ = false := by
  by_contra hne
  have htrue : b ⟨p, lt_trans hp u.2⟩ = true := by cases hb : b ⟨p, lt_trans hp u.2⟩ <;> simp_all
  have hpair : List.Pairwise (· < ·) (u :: xs) := h ▸ (List.pairwise_lt_finRange L).filter _
  rcases List.mem_cons.mp (h ▸ List.mem_filter.mpr ⟨List.mem_finRange _, htrue⟩ :
      (⟨p, lt_trans hp u.2⟩ : Fin L) ∈ u :: xs) with heq | htail
  · have : p = u.1 := congrArg Fin.val heq; omega
  · have : u.1 < p := (List.pairwise_cons.mp hpair).1 _ htail; omega

private lemma filter_finRange_tail_false (b : Fin L → Bool) {u v : Fin L} {xs ys : List (Fin L)}
    (hpair : List.Pairwise (· < ·) (xs ++ u :: v :: ys))
    (helem : ∀ ℓ : Fin L, b ℓ = true → ℓ ∈ xs ++ u :: v :: ys)
    {p : ℕ} (hp1 : u.1 < p) (hp2 : p < v.1) (hpL : p < L) : b ⟨p, hpL⟩ = false := by
  by_contra hne
  have htrue : b ⟨p, hpL⟩ = true := by cases hb : b ⟨p, hpL⟩ <;> simp_all
  rcases List.mem_append.mp (helem ⟨p, hpL⟩ htrue) with hxs | hrest
  · have : p < u.1 := (List.pairwise_append.mp hpair).2.2 _ hxs u List.mem_cons_self; omega
  · rcases List.mem_cons.mp hrest with hpu | hrest'
    · have : p = u.1 := congrArg Fin.val hpu; omega
    · rcases List.mem_cons.mp hrest' with hpv | hys
      · have : p = v.1 := congrArg Fin.val hpv; omega
      · have : v.1 < p := ((List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).2 |>
          List.pairwise_cons.mp).1 _ hys; omega

private lemma filter_finRange_after_last_false (b : Fin L → Bool) {u : Fin L} {xs : List (Fin L)}
    (hpair : List.Pairwise (· < ·) (xs ++ [u])) (helem : ∀ ℓ : Fin L, b ℓ = true → ℓ ∈ xs ++ [u])
    {p : ℕ} (hp1 : u.1 < p) (hpL : p < L) : b ⟨p, hpL⟩ = false := by
  by_contra hne
  have htrue : b ⟨p, hpL⟩ = true := by cases hb : b ⟨p, hpL⟩ <;> simp_all
  rcases List.mem_append.mp (helem ⟨p, hpL⟩ htrue) with hxs | hu
  · have : p < u.1 := (List.pairwise_append.mp hpair).2.2 _ hxs u List.mem_cons_self; omega
  · have : p = u.1 := congrArg Fin.val (List.mem_singleton.mp hu); omega

private lemma binarySegmentBoundGo_bound (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) (b : Fin L → Bool)
    (xs : List (Fin L)) (prev : Fin L) (ys : List (Fin L))
    (hsplit : (List.finRange L).filter (fun ℓ ↦ b ℓ) = xs ++ prev :: ys)
    (acc_mat : Matrix (Fin N_I) (Fin N_T) ℂ) (acc_bound : ℝ)
    (hacc : ‖acc_mat‖ ≤ acc_bound) (hacc_nn : 0 ≤ acc_bound) :
    let g : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1
    let rem : Matrix (Fin N_R) (Fin N_I) ℂ := if h : prev.1 = L - 1 then H_RI_L
      else H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
        descProd g (prev.1 + 1) (L - 1 - (prev.1 + 1)) * H_hop ⟨prev.1, by omega⟩
    ‖rem * (Θ prev * acc_mat)‖ ≤ binarySegmentBoundGo H_RI_L H_hop prev ys acc_bound := by
  let g : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun p ↦ if hp : p < L - 1 then
    H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1
  have helem : ∀ ℓ : Fin L, b ℓ = true → ℓ ∈ (List.finRange L).filter (fun ℓ ↦ b ℓ) :=
    fun ℓ hℓ ↦ List.mem_filter.mpr ⟨List.mem_finRange _, hℓ⟩
  induction ys generalizing xs prev acc_mat acc_bound with
  | nil =>
    rw [binarySegmentBoundGo]
    have hafter : ∀ p, prev.1 < p → ∀ hpL : p < L, b ⟨p, hpL⟩ = false := fun p hp1 hpL ↦
      filter_finRange_after_last_false b (hsplit ▸ (List.pairwise_lt_finRange L).filter _)
        (fun ℓ hℓ ↦ hsplit ▸ helem ℓ hℓ) hp1 hpL
    have hrem_eq : (if h : prev.1 = L - 1 then H_RI_L
        else H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
          descProd g (prev.1 + 1) (L - 1 - (prev.1 + 1)) * H_hop ⟨prev.1, by omega⟩) =
        H_RI_L * hopChainProd H_hop prev.1 (L - 1) := by
      by_cases hlast : prev.1 = L - 1
      · simp [hlast, hopChainProd_def]
      · simp only [hlast, ↓reduceDIte]
        have hprev_lt : prev.1 < L - 1 := by omega
        have htail := descProd_binary_eq_hopChainProd H_hop Θ b (lo := prev.1 + 1) (hi := L - 1)
          le_rfl (fun p hpL hp1 _ ↦ hafter p (by omega) hpL)
        rw [hafter (L - 1) (by omega) (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (by
          decide)), Matrix.mul_one, htail, hopChainProd_def, hopChainProd_def,
          show L - 1 - prev.1 = (L - 1 - (prev.1 + 1)) + 1 by omega,
          descProd_succ_right, Matrix.mul_assoc]; simp only [hprev_lt, ↓reduceDIte]
    change ‖_ * (Θ prev * acc_mat)‖ ≤ _; rw [hrem_eq]
    exact ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by
      simpa using mul_le_mul_of_nonneg_left
        (mul_le_mul (l2_opNorm_unitary_le_one (hΘ prev)) hacc (norm_nonneg _) zero_le_one)
        (norm_nonneg _))
  | cons y ys ih =>
    rw [binarySegmentBoundGo]
    have hpair : List.Pairwise (· < ·) (xs ++ prev :: y :: ys) :=
      hsplit ▸ (List.pairwise_lt_finRange L).filter _
    have hlt_py : prev < y :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 y List.mem_cons_self
    have hprev_lt : prev.1 < L - 1 := by have := y.2; have : prev.1 < y.1 := hlt_py; omega
    have hy_true : b y = true := by
      simpa using (List.mem_filter.mp (by rw [hsplit]; simp :
        y ∈ (List.finRange L).filter (fun ℓ ↦ b ℓ))).2
    let rem_y : Matrix (Fin N_R) (Fin N_I) ℂ := if h : y.1 = L - 1 then H_RI_L
      else H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
        descProd g (y.1 + 1) (L - 1 - (y.1 + 1)) * H_hop ⟨y.1, by omega⟩
    have hhop_mid : descProd g (prev.1 + 1) (y.1 - (prev.1 + 1)) * H_hop ⟨prev.1, hprev_lt⟩ =
        hopChainProd H_hop prev.1 y.1 := by
      have hmid_eq := descProd_binary_eq_hopChainProd H_hop Θ b (by have := y.2; omega)
        (fun p hpL hp1 hp2 ↦ filter_finRange_tail_false b hpair
          (fun ℓ hℓ ↦ hsplit ▸ helem ℓ hℓ) (by have : prev.1 + 1 ≤ p := hp1; omega) hp2 hpL)
      change descProd g (prev.1 + 1) (y.1 - (prev.1 + 1)) = hopChainProd H_hop (prev.1 + 1) y.1
        at hmid_eq
      rw [hmid_eq, hopChainProd_def, hopChainProd_def,
        show y.1 - prev.1 = (y.1 - (prev.1 + 1)) + 1 by have : prev.1 < y.1 := hlt_py; omega,
        descProd_succ_right]; simp only [hprev_lt, ↓reduceDIte]
    have hstep_eq : (if h : prev.1 = L - 1 then H_RI_L
        else H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
          descProd g (prev.1 + 1) (L - 1 - (prev.1 + 1)) * H_hop ⟨prev.1, by omega⟩) *
        (Θ prev * acc_mat) =
        rem_y * (Θ y * (hopChainProd H_hop prev.1 y.1 * (Θ prev * acc_mat))) := by
      simp only [show prev.1 ≠ L - 1 by omega, ↓reduceDIte]
      by_cases hy_last : y.1 = L - 1
      · have hy_eq : y = ⟨L - 1, by omega⟩ := Fin.ext hy_last
        have hdesc0 : descProd g (prev.1 + 1) (L - 1 - (prev.1 + 1)) * H_hop ⟨prev.1, hprev_lt⟩ =
            hopChainProd H_hop prev.1 (L - 1) := by simpa [hy_last] using hhop_mid
        rw [show rem_y = H_RI_L by simp [rem_y, hy_last], show b ⟨L - 1, by omega⟩ = true by
          rwa [← hy_eq], ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        simp only [Matrix.mul_assoc] at *
        conv_lhs => rw [← Matrix.mul_assoc _ (H_hop ⟨prev.1, hprev_lt⟩),
          ← Matrix.mul_assoc _ _ (Θ prev * acc_mat), hdesc0]
        conv_rhs => rw [hy_last, hy_eq]
        simp only [Matrix.mul_assoc]
      · have hy_lt : y.1 < L - 1 := by have := y.2; omega
        have hsplit_g : descProd g (prev.1 + 1) (L - 1 - (prev.1 + 1)) =
            descProd g (y.1 + 1) (L - 1 - (y.1 + 1)) * g y.1 *
              descProd g (prev.1 + 1) (y.1 - (prev.1 + 1)) := by
          have : prev.1 < y.1 := hlt_py
          have h1 := descProd_add g (prev.1 + 1) (L - 1 - (y.1 + 1)) (y.1 - (prev.1 + 1) + 1)
          rw [← show L - 1 - (prev.1 + 1) = (L - 1 - (y.1 + 1)) + (y.1 - (prev.1 + 1) + 1) by
              omega,
            show (prev.1 + 1) + (y.1 - (prev.1 + 1) + 1) = y.1 + 1 by omega, descProd_succ_left,
            show (prev.1 + 1) + (y.1 - (prev.1 + 1)) = y.1 by omega, ← Matrix.mul_assoc] at h1
          exact h1
        have hg_y : g y.1 = H_hop ⟨y.1, hy_lt⟩ * Θ y := by
          have hfin : (⟨y.1, by omega⟩ : Fin L) = y := rfl
          simp only [g, hy_lt, ↓reduceDIte, hfin, hy_true, ↓reduceIte]
        rw [show rem_y = H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
            descProd g (y.1 + 1) (L - 1 - (y.1 + 1)) * H_hop ⟨y.1, hy_lt⟩ by simp [rem_y, hy_last],
          hsplit_g, hg_y, ← hhop_mid]; simp only [Matrix.mul_assoc]
    have hnext_bound : ‖hopChainProd H_hop prev.1 y.1 * (Θ prev * acc_mat)‖ ≤
        ‖hopChainProd H_hop prev.1 y.1‖ * acc_bound :=
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _)
        (norm_nonneg _))).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (mul_le_mul (l2_opNorm_unitary_le_one (hΘ prev)) hacc (norm_nonneg _) zero_le_one)
          (norm_nonneg _))
    change ‖_ * (Θ prev * acc_mat)‖ ≤ _; rw [hstep_eq]
    exact ih (xs ++ [prev]) y (by simpa [List.append_assoc] using hsplit) _ _ hnext_bound
      (mul_nonneg (norm_nonneg _) hacc_nn)

/-- General segmented spectral-norm upper bound for every binary term `H^{(b)}` (`W = 0`, `W = 1`,
and `W ≥ 2`) under unitary scattering matrices `Θ_ℓ ∈ U(N_I)`. -/
theorem l2_opNorm_channelBinaryTerm_le_binarySegmentBound (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) (b : Fin L → Bool) :
    ‖channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ b‖ ≤
      binarySegmentBound H_RI_L H_hop H_IT_1 b := by
  cases hact : (List.finRange L).filter (fun ℓ ↦ b ℓ) with
  | nil =>
    rw [show b = fun _ ↦ false from funext (by simpa [List.filter_eq_nil_iff, List.mem_finRange]
      using hact), l2_opNorm_channelBinaryTerm_false, binarySegmentBound_false]
  | cons u ys =>
    rw [channelBinaryTerm_def, binarySegmentBound_def, hact, binarySegmentBoundList, norm_smul,
      show ‖((-1 : ℂ) ^ (L - hammingWeight b))‖ = 1 by simp [norm_pow], one_mul]
    let g : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * (if b ⟨p, by omega⟩ then Θ ⟨p, by omega⟩ else 1) else 1
    have hu_true : b u = true := by
      simpa using (List.mem_filter.mp (by rw [hact]; simp :
        u ∈ (List.finRange L).filter (fun ℓ ↦ b ℓ))).2
    have hhead_eq : descProd g 0 u.1 = hopChainProd H_hop 0 u.1 := by
      have h := descProd_binary_eq_hopChainProd H_hop Θ b (lo := 0) (hi := u.1)
        (by have := u.2; omega) fun p _ _ hp ↦ filter_finRange_head_false b hact hp
      rwa [Nat.sub_zero] at h
    let rem : Matrix (Fin N_R) (Fin N_I) ℂ := if h : u.1 = L - 1 then H_RI_L
      else H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
        descProd g (u.1 + 1) (L - 1 - (u.1 + 1)) * H_hop ⟨u.1, by omega⟩
    have hsplit_full : H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
        descProd g 0 (L - 1) * H_IT_1 = rem * (Θ u * (hopChainProd H_hop 0 u.1 * H_IT_1)) := by
      by_cases hu_last : u.1 = L - 1
      · have hu_eq : u = ⟨L - 1, by omega⟩ := Fin.ext hu_last
        rw [show rem = H_RI_L by simp [rem, hu_last], show b ⟨L - 1, by omega⟩ = true by
          rwa [← hu_eq], ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hu_eq,
          show descProd g 0 (L - 1) = hopChainProd H_hop 0 (L - 1) by
            simpa [hu_last] using hhead_eq]
        simp only [Matrix.mul_assoc]
      · have hu_lt : u.1 < L - 1 := by have := u.2; omega
        have hdesc_split : descProd g 0 (L - 1) =
            descProd g (u.1 + 1) (L - 1 - (u.1 + 1)) * g u.1 * descProd g 0 u.1 := by
          have h1 := descProd_add g 0 (L - 1 - (u.1 + 1)) (u.1 + 1)
          rw [← show L - 1 = (L - 1 - (u.1 + 1)) + (u.1 + 1) by omega, Nat.zero_add,
            descProd_succ_left, Nat.zero_add, ← Matrix.mul_assoc] at h1; exact h1
        have hg_u : g u.1 = H_hop ⟨u.1, hu_lt⟩ * Θ u := by
          have hfin : (⟨u.1, by omega⟩ : Fin L) = u := rfl
          simp only [g, hu_lt, ↓reduceDIte, hfin, hu_true, ↓reduceIte]
        rw [show rem = H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
            descProd g (u.1 + 1) (L - 1 - (u.1 + 1)) * H_hop ⟨u.1, hu_lt⟩ by simp [rem, hu_last],
          hdesc_split, hg_u, ← hhead_eq]; simp only [Matrix.mul_assoc]
    change ‖H_RI_L * (if b ⟨L - 1, by omega⟩ then Θ ⟨L - 1, by omega⟩ else 1) *
      descProd g 0 (L - 1) * H_IT_1‖ ≤ _
    rw [hsplit_full]
    exact binarySegmentBoundGo_bound hL H_RI_L H_hop Θ hΘ b [] u ys (by simpa using hact) _ _
      le_rfl (norm_nonneg _)

/-- Single-active-RIS (`W = 1`) upper bound for `channelBinaryTerm`. -/
theorem l2_opNorm_channelBinaryTerm_single_le (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) (u : Fin L) :
    ‖channelBinaryTerm hL H_RI_L H_hop H_IT_1 Θ (fun ℓ ↦ decide (ℓ = u))‖ ≤
      ‖H_RI_L * hopChainProd H_hop u.1 (L - 1)‖ * ‖hopChainProd H_hop 0 u.1 * H_IT_1‖ := by
  rw [← binarySegmentBound_single H_RI_L H_hop H_IT_1 u]
  exact l2_opNorm_channelBinaryTerm_le_binarySegmentBound hL H_RI_L H_hop H_IT_1 Θ hΘ _

/-- Combined closed-form upper bound on the physics-compliant channel gain `‖H‖^2` over all
unitary RIS scattering matrices: `‖H‖^2 ≤ (∑_{b ∈ {0,1}^L} binarySegmentBound b)^2`. -/
theorem l2_opNorm_channelPhysics_sq_le_sum_segmentBounds_sq (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelPhysics hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
      (∑ b : Fin L → Bool, binarySegmentBound H_RI_L H_hop H_IT_1 b) ^ 2 :=
  (l2_opNorm_channelPhysics_sq_le_sum_binaryTerms_sq hL H_RI_L H_hop H_IT_1 Θ).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.sum_le_sum fun b _ ↦
      l2_opNorm_channelBinaryTerm_le_binarySegmentBound hL H_RI_L H_hop H_IT_1 Θ hΘ b) 2)

/-- Four-term expansion of the `L = 2` physics-compliant multi-hop channel:
`H = H_{RI,2} Θ_2 H_{2,1} Θ_1 H_{IT,1} - H_{RI,2} Θ_2 H_{2,1} H_{IT,1}`
`  - H_{RI,2} H_{2,1} Θ_1 H_{IT,1} + H_{RI,2} H_{2,1} H_{IT,1}`. -/
theorem channelPhysics_two_ris_eq (H_RI_2 : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin 2 → Matrix (Fin N_I) (Fin N_I) ℂ) :
    channelPhysics (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1 Θ =
      H_RI_2 * Θ 1 * H_hop 0 * Θ 0 * H_IT_1 - H_RI_2 * Θ 1 * H_hop 0 * H_IT_1 -
        H_RI_2 * H_hop 0 * Θ 0 * H_IT_1 + H_RI_2 * H_hop 0 * H_IT_1 := by
  rw [channelPhysics_def]
  simp only [Nat.reduceSub, descProd_one, Nat.lt_one_iff, ↓reduceDIte, Fin.mk_one, Fin.mk_zero,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

private lemma sum_finTwo_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ b : Fin 2 → Bool, f b) = f (fun _ ↦ true) + f (fun ℓ ↦ decide (ℓ = 0)) +
      f (fun ℓ ↦ decide (ℓ = 1)) + f (fun _ ↦ false) := by
  let b11 : Fin 2 → Bool := fun _ ↦ true
  let b10 : Fin 2 → Bool := fun ℓ ↦ decide (ℓ = 0)
  let b01 : Fin 2 → Bool := fun ℓ ↦ decide (ℓ = 1)
  let b00 : Fin 2 → Bool := fun _ ↦ false
  have hsub : Finset.univ = ({b11, b10, b01, b00} : Finset (Fin 2 → Bool)) := by
    ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb0 : b 0 <;> cases hb1 : b 1
    · right; right; right; ext i; fin_cases i <;> simp [b00, hb0, hb1]
    · right; right; left; ext i; fin_cases i <;> simp [b01, hb0, hb1]
    · right; left; ext i; fin_cases i <;> simp [b10, hb0, hb1]
    · left; ext i; fin_cases i <;> simp [b11, hb0, hb1]
  rw [hsub]
  simp [show b11 ≠ b10 from fun h ↦ by simpa [b11, b10] using congrFun h 1,
    show b11 ≠ b01 from fun h ↦ by simpa [b11, b01] using congrFun h 0,
    show b11 ≠ b00 from fun h ↦ by simpa [b11, b00] using congrFun h 0,
    show b10 ≠ b01 from fun h ↦ by simpa [b10, b01] using congrFun h 0,
    show b10 ≠ b00 from fun h ↦ by simpa [b10, b00] using congrFun h 0,
    show b01 ≠ b00 from fun h ↦ by simpa [b01, b00] using congrFun h 1, add_assoc]
  dsimp [b11, b10, b01, b00]

/-- Sum of `binarySegmentBound` over `Fin 2 → Bool` recovers the explicit 4-term `L = 2` bound. -/
theorem sum_binarySegmentBound_two_ris (H_RI_2 : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) :
    (∑ b : Fin 2 → Bool, binarySegmentBound H_RI_2 H_hop H_IT_1 b) =
      ‖H_RI_2‖ * ‖H_hop 0‖ * ‖H_IT_1‖ + ‖H_RI_2‖ * ‖H_hop 0 * H_IT_1‖ +
        ‖H_RI_2 * H_hop 0‖ * ‖H_IT_1‖ + ‖H_RI_2 * H_hop 0 * H_IT_1‖ := by
  have h11 : binarySegmentBound (L := 2) H_RI_2 H_hop H_IT_1 (fun _ ↦ true) =
      ‖H_RI_2‖ * ‖H_hop 0‖ * ‖H_IT_1‖ := by
    simpa [hopChainProd_def] using binarySegmentBound_of_strictMono (by decide : 1 ≤ 2)
      H_RI_2 H_hop H_IT_1 (fun _ ↦ true) id strictMono_id (fun ℓ ↦ by simp)
  have h01 : binarySegmentBound (L := 2) H_RI_2 H_hop H_IT_1 (fun ℓ ↦ decide (ℓ = 1)) =
      ‖H_RI_2‖ * ‖H_hop 0 * H_IT_1‖ := by
    simpa [hopChainProd_def] using binarySegmentBound_single (L := 2) H_RI_2 H_hop H_IT_1 1
  have h10 : binarySegmentBound (L := 2) H_RI_2 H_hop H_IT_1 (fun ℓ ↦ decide (ℓ = 0)) =
      ‖H_RI_2 * H_hop 0‖ * ‖H_IT_1‖ := by
    simpa [hopChainProd_def] using binarySegmentBound_single (L := 2) H_RI_2 H_hop H_IT_1 0
  have h00 : binarySegmentBound (L := 2) H_RI_2 H_hop H_IT_1 (fun _ ↦ false) =
      ‖H_RI_2 * H_hop 0 * H_IT_1‖ := by
    simpa [hopChainProd_def] using binarySegmentBound_false (L := 2) H_RI_2 H_hop H_IT_1
  rw [sum_finTwo_bool, h11, h10, h01, h00]; ring

/-- Explicit `L = 2` specialization of the physics-compliant upper bound:
`‖H‖^2 ≤ (‖H_{RI,2}‖ ‖H_{2,1}‖ ‖H_{IT,1}‖ + ‖H_{RI,2}‖ ‖H_{2,1} H_{IT,1}‖`
`         + ‖H_{RI,2} H_{2,1}‖ ‖H_{IT,1}‖ + ‖H_{RI,2} H_{2,1} H_{IT,1}‖)^2`. -/
theorem l2_opNorm_channelPhysics_two_ris_sq_le (H_RI_2 : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin 2 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelPhysics (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1 Θ‖ ^ 2 ≤
      (‖H_RI_2‖ * ‖H_hop 0‖ * ‖H_IT_1‖ + ‖H_RI_2‖ * ‖H_hop 0 * H_IT_1‖ +
        ‖H_RI_2 * H_hop 0‖ * ‖H_IT_1‖ + ‖H_RI_2 * H_hop 0 * H_IT_1‖) ^ 2 := by
  rw [← sum_binarySegmentBound_two_ris H_RI_2 H_hop H_IT_1]
  exact l2_opNorm_channelPhysics_sq_le_sum_segmentBounds_sq (by decide : 1 ≤ 2)
    H_RI_2 H_hop H_IT_1 Θ hΘ

end BinaryExpansionAndBounds

/-! ### Widely Used Multi-Hop Upper Bound and Unitary BD-RIS Tightness -/

section WidelyUsedBoundsAndTightness

variable {N_T N_R L N_I : ℕ}

/-- Spectral-norm upper bound for the widely used multi-hop channel model over all unitary
scattering matrices:
`‖H'‖^2 ≤ ‖H_{RI,L}‖^2 (∏_{p=0}^{L-2} ‖H_{p+1,p}‖^2) ‖H_{IT,1}‖^2`. -/
theorem l2_opNorm_channelWidelyUsed_sq_le (hL : 1 ≤ L)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 ≤
      ‖H_RI_L‖ ^ 2 * (∏ p : Fin (L - 1), ‖H_hop p‖ ^ 2) * ‖H_IT_1‖ ^ 2 := by
  have hdesc : ‖descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1)‖ ≤ ∏ p : Fin (L - 1), ‖H_hop p‖ := by
    refine (l2_opNorm_descProd_le _ 0 (L - 1)).trans ?_
    rw [Finset.prod_fin_eq_prod_range (fun p : Fin (L - 1) ↦ ‖H_hop p‖)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
    have ht' : t < L - 1 := Finset.mem_range.mp ht
    simp only [Nat.zero_add, ht', ↓reduceDIte]
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (l2_opNorm_unitary_le_one (hΘ _)) (norm_nonneg _))
  have hnorm : ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ≤
      ‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖ := by
    rw [channelWidelyUsed_def]
    let D := descProd (fun p ↦ if hp : p < L - 1 then
      H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1)
    have h1 := (Matrix.l2_opNorm_mul (H_RI_L * Θ ⟨L - 1, by omega⟩ * D) H_IT_1).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ D) (norm_nonneg _))
    have h2 : ‖H_RI_L * Θ ⟨L - 1, by omega⟩‖ ≤ ‖H_RI_L‖ := (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (l2_opNorm_unitary_le_one (hΘ _)) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h2 hdesc (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  simpa [mul_pow, Finset.prod_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Two-RIS (`L = 2`) specialization of the widely used channel gain upper bound:
`‖H'‖^2 ≤ ‖H_{RI,2}‖^2 ‖H_{2,1}‖^2 ‖H_{IT,1}‖^2`. -/
theorem l2_opNorm_channelWidelyUsed_two_ris_sq_le (H_RI_2 : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin 1 → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin 2 → Matrix (Fin N_I) (Fin N_I) ℂ)
    (hΘ : ∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) :
    ‖channelWidelyUsed (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1 Θ‖ ^ 2 ≤
      ‖H_RI_2‖ ^ 2 * ‖H_hop 0‖ ^ 2 * ‖H_IT_1‖ ^ 2 := by
  simpa [Fin.prod_univ_one] using
    l2_opNorm_channelWidelyUsed_sq_le (by decide : 1 ≤ 2) H_RI_2 H_hop H_IT_1 Θ hΘ

private lemma toEuclideanLin_mul_apply {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [← Matrix.mulVec_mulVec]

private lemma exists_unitary_mulVec_eq {n : ℕ}
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, Matrix.toEuclideanLin U x = y := by
  let x' : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨x, by simpa using hx⟩
  let y' : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨y, by simpa using hy⟩
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) x' y'
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (𝕜 := ℂ) (ι := Fin n) e
  refine ⟨U.1, U.2, ?_⟩
  have hval : ((e • x' : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      EuclideanSpace ℂ (Fin n)) = y := congrArg Subtype.val he
  rwa [LinearIsometryEquiv.coe_smul_unitSphere, ← hU,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at hval

/-- Tightness of the widely used multi-hop upper bound over unitary BD-RIS architectures:
for any nonempty MIMO dimensions and any channel matrices `(H_{RI,L}, H_{hop}, H_{IT,1})`, there
exist unitary matrices `Θ_ℓ ∈ U(N_I)` achieving exact equality
`‖H'‖^2 = ‖H_{RI,L}‖^2 (∏_{p=0}^{L-2} ‖H_{p+1,p}‖^2) ‖H_{IT,1}‖^2`. -/
theorem exists_unitary_channelWidelyUsed_sq_eq (hL : 1 ≤ L)
    (hNR : 0 < N_R) (hNT : 0 < N_T) (hNI : 0 < N_I)
    (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ) (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) :
    ∃ Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ, (∀ ℓ, Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ) ∧
      ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ ^ 2 =
        ‖H_RI_L‖ ^ 2 * (∏ p : Fin (L - 1), ‖H_hop p‖ ^ 2) * ‖H_IT_1‖ ^ 2 := by
  let hIT := exists_dominant_singular_vectors_eq_opNorm_sq hNI hNT H_IT_1
  let hRI := exists_dominant_singular_vectors_eq_opNorm_sq hNR hNI H_RI_L
  let hHop := fun p : Fin (L - 1) ↦ exists_dominant_singular_vectors_eq_opNorm_sq hNI hNI (H_hop p)
  let outVec : Fin L → EuclideanSpace ℂ (Fin N_I) := fun ℓ ↦
    if h0 : ℓ.1 = 0 then hIT.choose else (hHop ⟨ℓ.1 - 1, by omega⟩).choose
  let inVec : Fin L → EuclideanSpace ℂ (Fin N_I) := fun ℓ ↦
    if hlast : ℓ.1 = L - 1 then hRI.choose_spec.choose_spec.choose
    else (hHop ⟨ℓ.1, by omega⟩).choose_spec.choose_spec.choose
  have hout_norm (ℓ : Fin L) : ‖outVec ℓ‖ = 1 := by
    dsimp only [outVec]; split_ifs
    exacts [hIT.choose_spec.choose_spec.choose_spec.1,
      (hHop _).choose_spec.choose_spec.choose_spec.1]
  have hin_norm (ℓ : Fin L) : ‖inVec ℓ‖ = 1 := by
    dsimp only [inVec]; split_ifs
    exacts [hRI.choose_spec.choose_spec.choose_spec.2.2.1,
      (hHop _).choose_spec.choose_spec.choose_spec.2.2.1]
  have halign (ℓ : Fin L) := exists_unitary_mulVec_eq (hout_norm ℓ) (hin_norm ℓ)
  let Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ := fun ℓ ↦ (halign ℓ).choose
  have hΘ_mem (ℓ : Fin L) : Θ ℓ ∈ Matrix.unitaryGroup (Fin N_I) ℂ := (halign ℓ).choose_spec.1
  have hΘ_map (ℓ : Fin L) : Matrix.toEuclideanLin (Θ ℓ) (outVec ℓ) = inVec ℓ :=
    (halign ℓ).choose_spec.2
  refine ⟨Θ, hΘ_mem, le_antisymm
    (l2_opNorm_channelWidelyUsed_sq_le hL H_RI_L H_hop H_IT_1 Θ hΘ_mem) ?_⟩
  let v₀ : EuclideanSpace ℂ (Fin N_T) := hIT.choose_spec.choose_spec.choose
  have hdesc_act : ∀ k (hk : k ≤ L - 1), Matrix.toEuclideanLin
      (descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 k *
        H_IT_1) v₀ =
      ((∏ t ∈ Finset.range k, if ht : t < L - 1 then ‖H_hop ⟨t, ht⟩‖ else 1) * ‖H_IT_1‖ : ℂ) •
        outVec ⟨k, by omega⟩ := fun k ↦ by
    induction k with
    | zero => intro _; simpa [v₀, outVec] using hIT.choose_spec.choose_spec.choose_spec.2.2.2.1
    | succ k ih =>
      intro hk; have hk1 : k < L - 1 := by omega
      rw [show descProd (fun p ↦ if hp : p < L - 1 then
            H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (k + 1) * H_IT_1 =
          (H_hop ⟨k, hk1⟩ * Θ ⟨k, by omega⟩) * (descProd (fun p ↦ if hp : p < L - 1 then
            H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 k * H_IT_1) by
          rw [descProd_succ_left, Nat.zero_add]; simp only [hk1, ↓reduceDIte, Matrix.mul_assoc],
        toEuclideanLin_mul_apply, ih (by omega), map_smul, toEuclideanLin_mul_apply,
        hΘ_map ⟨k, by omega⟩, show inVec ⟨k, by omega⟩ =
          (hHop ⟨k, hk1⟩).choose_spec.choose_spec.choose by simp [inVec, show k ≠ L - 1 by omega],
        (hHop ⟨k, hk1⟩).choose_spec.choose_spec.choose_spec.2.2.2.1,
        ← show outVec ⟨k + 1, by omega⟩ = (hHop ⟨k, hk1⟩).choose by simp [outVec],
        smul_smul, Finset.prod_range_succ]
      simp only [hk1, ↓reduceDIte]; congr 1; push_cast; ring
  have hfull_act : Matrix.toEuclideanLin (channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ) v₀ =
      ((‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖ : ℝ) : ℂ) • hRI.choose := by
    rw [channelWidelyUsed_def, show H_RI_L * Θ ⟨L - 1, by omega⟩ *
          descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1)
            0 (L - 1) * H_IT_1 =
        (H_RI_L * Θ ⟨L - 1, by omega⟩) * (descProd (fun p ↦ if hp : p < L - 1 then
          H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) * H_IT_1) by
        simp only [Matrix.mul_assoc],
      toEuclideanLin_mul_apply, hdesc_act (L - 1) le_rfl, map_smul, toEuclideanLin_mul_apply,
      hΘ_map ⟨L - 1, by omega⟩, show inVec ⟨L - 1, by omega⟩ =
        hRI.choose_spec.choose_spec.choose by simp [inVec],
      hRI.choose_spec.choose_spec.choose_spec.2.2.2.1, smul_smul,
      Finset.prod_fin_eq_prod_range (fun p : Fin (L - 1) ↦ ‖H_hop p‖)]
    congr 1; push_cast; ring
  have hnonneg : 0 ≤ ‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (norm_nonneg _)
  have hnorm_ge : ‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖ ≤
      ‖channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ‖ := by
    have hmv := Matrix.l2_opNorm_mulVec (channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ) v₀
    rw [hIT.choose_spec.choose_spec.choose_spec.2.2.1, mul_one] at hmv
    rwa [← show ‖Matrix.toEuclideanLin (channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ) v₀‖ =
        ‖H_RI_L‖ * (∏ p : Fin (L - 1), ‖H_hop p‖) * ‖H_IT_1‖ by
      rw [hfull_act, norm_smul, hRI.choose_spec.choose_spec.choose_spec.1, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hnonneg]]
  simpa [mul_pow, Finset.prod_pow] using pow_le_pow_left₀ hnonneg hnorm_ge 2

end WidelyUsedBoundsAndTightness

end Papers.arxiv_2411_06309
