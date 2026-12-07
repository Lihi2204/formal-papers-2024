module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Papers.arxiv_2401_07317.FormsAndDeterminants
public import Papers.arxiv_2401_07317.UltrametricBalls
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.VecNotation

/-!
# Orthogonality, Limit Trigonometry, and Complex Formalism

Formalizes Sections 3.1–3.3 (lines 1242–1774) of `main.tex`
(`arXiv:2401.07317v2`) strictly inside `namespace Papers.arxiv_2401_07317` under standard Lean
axioms.

## Main declarations

* `phiOrthogonal`, `fOrthogonal`, `phiTripleInner`, `boxTripleInner`, `IsFRightAngled`,
  `expl_euclid_right_not_fRightAngled`, `isFRightAngled_iff_forall_phi`,
  `euclidRightAngled_of_isFRightAngled`, `exists_pair_partition_of_isFRightAngled_zero`,
  `isFRightAngled_zero_fin2_iff`, `phiDist_sq_add_of_isFRightAngled`,
  `boxDist_eq_max_of_isFRightAngled` (Section 3.1).
* `phiCos`, `boxCos`, `phiSin`, `boxSin`, `vec2ToComplex`, `phiCos_eq_realOddRoot_cos_angle`,
  `phiSin_eq_realOddRoot_sin_oangle`, `trigo`, `unitSquare`, `sqPtA`–`sqPtH`,
  `unitSquare_eq_boxDist_sphere`, `unitSquare_eq_union_segments`, `alphaMap_on_segments`, `e1Vec`,
  `alphaMap`, `alphaInv`, `bijOn_alphaMap`, `pcos`, `psin`, `paperPsin`, `max_abs_pcos_abs_psin`
  (Section 3.2).
* `phiCircle`, `cPhiCircle`, `cBoxCircle`, `phiNatural`, `phiNaturalInv`, `phiNatural_real_smul`,
  `phiNaturalInv_polar`, `cPhiMul`, `cBoxMul`, `complexRepMat`, `boxMatMul`,
  `boxMatMul_complexRepMat`, `cPhiNorm`, `cBoxNorm`, `cBoxplus`,
  `exists_theta_eq_cBoxNorm_mul_pcos_psin`, `cBoxMul_star_self`, `cBoxMul_inv_cancel`,
  `cBoxMul_mem_cBoxCircle`, `cBoxNorm_cBoxMul` (Section 3.3).

## Source correspondence

- `lines 1246–1452`: Section 3.1 (`\subsection{Orthogonality and Pythagorean Properties in Limit}`).
- `lines 1453–1708`: Section 3.2 (`\subsection{Cosine, Sine in Limit and some Parametrization...}`).
- `lines 1709–1774`: Section 3.3 (`\subsection{Some Formalism on the Complex Scalar Field}`).

## Formalization Notes handled

- Lines 1626–1634 (`alphaMap` codomain): resolving the `[a, b] ∩ [h, a] = {a}` endpoint overlap so
  `α(a) = 0` (`line 1632`) yields a bijection onto `[0, 8)` (`bijOn_alphaMap`) rather than `[0, 8]`.
- Eq. (1697) and Eq. (1702) (`psin`): Eq. (1697) wrote `sin_∞(α⁻¹(θ), e₁)` instead of
  `sin_∞(e₁, α⁻¹(θ))`, and Eq. (1702) wrote `8 - θ` instead of `θ - 8` on `[7, 8]`.
- Lines 1720–1721 (`φ_p^♮` homogeneity): `φ_p^♮` is `(2p+1)`-homogeneous (`phiNatural_real_smul`).
- Eqs. (1727), (1729), (1731–1732) (`z ·_p w` and `z ⊠ w`): real part has `ac` rather than `ab`,
  and imaginary part in Eq. (1727) has `φ_p(a)φ_p(d)` (`cPhiMul_eq`, `cBoxMul`).
- Lemma (line 1746, part `(c)`): uses `cBoxMul` (`⊠`) rather than `*` (`cBoxMul_inv_cancel`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_07317

/-! ### Private arithmetic and limit helpers -/
section Helpers
private lemma realOddPow_nonneg_of (p : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ realOddPow p a :=
  (realOddPow_nonneg_iff p).mpr ha
private lemma tendsto_realOddRoot_const_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ realOddRoot p c) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := (tendsto_const_nhds (x := c)).rpow hexp (Or.inl hc.ne')
  rw [Real.rpow_zero] at hrpow; exact hrpow.congr fun p ↦ (realOddRoot_of_nonneg hc.le).symm
private lemma phiAdd_nonneg_between_max {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ phiAdd p a b ∧ phiAdd p a b ≤ realOddRoot p 2 * max a b := by
  constructor
  · rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), realOddRoot_le_realOddRoot_iff]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [realOddPow_nonneg_of p ha]
    · rw [max_eq_left hba]; linarith [realOddPow_nonneg_of p hb]
  · rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), ← realOddRoot_mul,
      realOddRoot_le_realOddRoot_iff]
    linarith [(realOddPow_le_realOddPow_iff p).mpr (le_max_left a b),
      (realOddPow_le_realOddPow_iff p).mpr (le_max_right a b)]
private lemma tendsto_phiAdd_max_of_nonneg {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha_nn : ∀ p, 0 ≤ a p) (hb_nn : ∀ p, 0 ≤ b p)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun p ↦ phiAdd p (a p) (b p)) atTop (𝓝 (max a₀ b₀)) := by
  have hmax : Tendsto (fun p ↦ max (a p) (b p)) atTop (𝓝 (max a₀ b₀)) := ha.sup_nhds hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax ?_
    (fun p ↦ (phiAdd_nonneg_between_max (ha_nn p) (hb_nn p)).1)
    (fun p ↦ (phiAdd_nonneg_between_max (ha_nn p) (hb_nn p)).2)
  simpa only [one_mul] using (tendsto_realOddRoot_const_one two_pos).mul hmax
private lemma norm_fin2_eq_max (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
    (max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1))
  fin_cases i <;> simp [Real.norm_eq_abs]

end Helpers

/-! ### Orthogonality and Idempotent Pythagorean Theorem -/

section Orthogonality

/-- Vectors `x, y : Fin n → ℝ` are `φ_p`-orthogonal if `⟨x, y⟩_p = 0`. -/
noncomputable def phiOrthogonal (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  phiInner p x y = 0
theorem phiOrthogonal_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiOrthogonal p x y ↔ phiInner p x y = 0 := Iff.rfl
theorem phiOrthogonal_comm (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiOrthogonal p x y ↔ phiOrthogonal p y x := by
  rw [phiOrthogonal_def, phiOrthogonal_def, phiInner_comm]

/-- Vectors `x, y : Fin n → ℝ` are `ϝ`-orthogonal if `⟨x, y⟩_∞ = 0`. -/
noncomputable def fOrthogonal {n : ℕ} (x y : Fin n → ℝ) : Prop := boxInner x y = 0
theorem fOrthogonal_def {n : ℕ} (x y : Fin n → ℝ) : fOrthogonal x y ↔ boxInner x y = 0 := Iff.rfl
theorem fOrthogonal_comm {n : ℕ} (x y : Fin n → ℝ) : fOrthogonal x y ↔ fOrthogonal y x := by
  rw [fOrthogonal_def, fOrthogonal_def, boxInner_comm]
theorem fOrthogonal_iff_forall_phiOrthogonal {n : ℕ} (x y : Fin n → ℝ) :
    fOrthogonal x y ↔ ∀ p : ℕ, phiOrthogonal p x y := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · rw [phiOrthogonal_def, phiInner_eq_phiFinsetSum]
    rw [fOrthogonal_def, boxInner_def] at h
    exact phiFinsetSum_eq_zero_of_fsum_eq_zero h p
  · rw [fOrthogonal_def]
    exact tendsto_nhds_unique (tendsto_phiInner_boxInner x y)
      (tendsto_const_nhds.congr fun p ↦ (h p).symm)

/-- The `φ_p`-triple scalar product `⟨x ⊖_p z, y ⊖_p z⟩_p` measuring right angles at `z`. -/
noncomputable def phiTripleInner (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) : ℝ :=
  phiInner p (vecPhiSub p x z) (vecPhiSub p y z)
theorem phiTripleInner_def (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiTripleInner p x y z = phiInner p (vecPhiSub p x z) (vecPhiSub p y z) := rfl
theorem phiTripleInner_comm (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiTripleInner p x y z = phiTripleInner p y x z := by
  rw [phiTripleInner_def, phiInner_comm, phiTripleInner_def]
@[simp, grind =] theorem phiTripleInner_zero_right (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiTripleInner p x y 0 = phiInner p x y := by
  rw [phiTripleInner_def]
  have hz (u : Fin n → ℝ) : vecPhiSub p u 0 = u := funext fun i ↦ by simp
  rw [hz x, hz y]

/-- Expansion of `⟨x ⊖_p z, y ⊖_p z⟩_p` as a `φ_p`-sum over `Fin 4 × Fin n`. -/
theorem phiTripleInner_eq_phiFinsetSum (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiTripleInner p x y z = phiFinsetSum p (Finset.univ : Finset (Fin 4 × Fin n)) fun k ↦
      match k.1 with
      | 0 => x k.2 * y k.2
      | 1 => -(x k.2 * z k.2)
      | 2 => -(y k.2 * z k.2)
      | 3 => z k.2 ^ 2 := by
  rw [phiTripleInner_def, phiInner_eq_phiFinsetSum, phiFinsetSum_def, phiFinsetSum_def]
  congr 1; rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hterm (i : Fin n) : realOddPow p (vecPhiSub p x z i * vecPhiSub p y z i) =
      realOddPow p (x i * y i) + realOddPow p (-(x i * z i)) +
        realOddPow p (-(y i * z i)) + realOddPow p (z i ^ 2) := by
    rw [vecPhiSub_apply, vecPhiSub_apply, phiSub_eq, phiSub_eq, realOddPow_mul,
      realOddPow_realOddRoot, realOddPow_realOddRoot, realOddPow_mul, realOddPow_neg,
      realOddPow_mul, realOddPow_neg, realOddPow_mul, realOddPow_pow]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- Four-fold `φ_p`-addition expansion of `⟨x ⊖_p z, y ⊖_p z⟩_p`. -/
theorem phiTripleInner_eq_phiAdd4 (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiTripleInner p x y z =
      phiAdd p (phiAdd p (phiAdd p (phiFinsetSum p Finset.univ fun i ↦ x i * y i)
        (phiFinsetSum p Finset.univ fun i ↦ -(x i * z i)))
        (phiFinsetSum p Finset.univ fun i ↦ -(y i * z i)))
        (phiFinsetSum p Finset.univ fun i ↦ z i ^ 2) := by
  apply realOddPow_injective p
  rw [phiTripleInner_eq_phiFinsetSum, realOddPow_phiFinsetSum, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  simp only [realOddPow_phiAdd, realOddPow_phiFinsetSum]

/-- The limit triple scalar product `⟨⟨x, y, z⟩⟩_∞ = lim_{p → ∞} ⟨x ⊖_p z, y ⊖_p z⟩_p`. -/
noncomputable def boxTripleInner {n : ℕ} (x y z : Fin n → ℝ) : ℝ :=
  fsum (Finset.univ : Finset (Fin 4 × Fin n)) fun k ↦
    match k.1 with
    | 0 => x k.2 * y k.2
    | 1 => -(x k.2 * z k.2)
    | 2 => -(y k.2 * z k.2)
    | 3 => z k.2 ^ 2
theorem boxTripleInner_def {n : ℕ} (x y z : Fin n → ℝ) :
    boxTripleInner x y z = fsum (Finset.univ : Finset (Fin 4 × Fin n)) fun k ↦
      match k.1 with
      | 0 => x k.2 * y k.2
      | 1 => -(x k.2 * z k.2)
      | 2 => -(y k.2 * z k.2)
      | 3 => z k.2 ^ 2 := rfl
theorem tendsto_phiTripleInner_boxTripleInner {n : ℕ} (x y z : Fin n → ℝ) :
    Tendsto (fun p ↦ phiTripleInner p x y z) atTop (𝓝 (boxTripleInner x y z)) := by
  simpa only [phiTripleInner_eq_phiFinsetSum, boxTripleInner_def] using
    tendsto_phiFinsetSum_fsum (Finset.univ : Finset (Fin 4 × Fin n)) _
theorem boxTripleInner_comm {n : ℕ} (x y z : Fin n → ℝ) :
    boxTripleInner x y z = boxTripleInner y x z :=
  tendsto_nhds_unique (tendsto_phiTripleInner_boxTripleInner x y z)
    ((tendsto_phiTripleInner_boxTripleInner y x z).congr fun p ↦ (phiTripleInner_comm p x y z).symm)
@[simp, grind =] theorem boxTripleInner_zero_right {n : ℕ} (x y : Fin n → ℝ) :
    boxTripleInner x y 0 = boxInner x y :=
  tendsto_nhds_unique (tendsto_phiTripleInner_boxTripleInner x y 0)
    ((tendsto_phiInner_boxInner x y).congr fun p ↦ (phiTripleInner_zero_right p x y).symm)

/-- A triple `[x, y, z]` is `ϝ`-right-angled at `z` if `⟨⟨x, y, z⟩⟩_∞ = 0`. -/
noncomputable def IsFRightAngled {n : ℕ} (x y z : Fin n → ℝ) : Prop := boxTripleInner x y z = 0
theorem IsFRightAngled_def {n : ℕ} (x y z : Fin n → ℝ) :
    IsFRightAngled x y z ↔ boxTripleInner x y z = 0 := Iff.rfl
theorem isFRightAngled_comm {n : ℕ} (x y z : Fin n → ℝ) :
    IsFRightAngled x y z ↔ IsFRightAngled y x z := by
  rw [IsFRightAngled_def, IsFRightAngled_def, boxTripleInner_comm]
theorem isFRightAngled_zero_iff {n : ℕ} (x y : Fin n → ℝ) :
    IsFRightAngled x y 0 ↔ fOrthogonal x y := by
  rw [IsFRightAngled_def, boxTripleInner_zero_right, fOrthogonal_def]

/-- Counterexample in `ℝ³`: `[(1,-2,-1), (2,3,-2), (3,2,-3)]` is a Euclidean right-angled
triangle at `z`, yet `⟨⟨x, y, z⟩⟩_∞ = 9 ≠ 0` so it is not `ϝ`-right-angled. -/
theorem expl_euclid_right_not_fRightAngled :
    let x : Fin 3 → ℝ := ![1, -2, -1]
    let y : Fin 3 → ℝ := ![2, 3, -2]
    let z : Fin 3 → ℝ := ![3, 2, -3]
    inner ℝ (WithLp.toLp 2 (x - z)) (WithLp.toLp 2 (y - z)) = 0 ∧
      boxTripleInner x y z = 9 ∧ ¬ IsFRightAngled x y z := by
  intro x y z
  have hinner : inner ℝ (WithLp.toLp 2 (x - z)) (WithLp.toLp 2 (y - z)) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [x, y, z, RCLike.inner_apply, conj_trivial]
  let f : Fin 4 × Fin 3 → ℝ := fun k ↦
    match k.1 with
    | 0 => x k.2 * y k.2
    | 1 => -(x k.2 * z k.2)
    | 2 => -(y k.2 * z k.2)
    | 3 => z k.2 ^ 2
  have hpos : 0 < symmCount Finset.univ f 9 :=
    symmCount_pos_of_witness (Finset.mem_univ ((3 : Fin 4), (0 : Fin 3)))
      (by norm_num [f, z]) fun k _ hk ↦ by
      rcases k with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> norm_num [f, x, y, z] at hk
  have hmax : ∀ a : ℝ, |(9 : ℝ)| < |a| → symmCount Finset.univ f a = 0 := fun a ha ↦
    symmCount_eq_zero_of_abs_lt_all fun k _ ↦ by
      rcases k with ⟨a', b'⟩
      have hle : |f (a', b')| ≤ 9 := by
        fin_cases a' <;> fin_cases b' <;> norm_num [f, x, y, z]
      exact hle.trans_lt (by simpa using ha)
  have hbox : boxTripleInner x y z = 9 := by
    rw [boxTripleInner_def]; exact eq_fsum_of_symmCount hpos hmax
  exact ⟨hinner, hbox, fun h ↦ by rw [IsFRightAngled_def, hbox] at h; norm_num at h⟩

/-- Equivalence: `[x, y, z]` is `ϝ`-right-angled at `z` iff it is `φ_p`-right-angled at `z` for
all `p : ℕ`. -/
theorem isFRightAngled_iff_forall_phi {n : ℕ} (x y z : Fin n → ℝ) :
    IsFRightAngled x y z ↔ ∀ p : ℕ, phiTripleInner p x y z = 0 := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · rw [IsFRightAngled_def, boxTripleInner_def] at h
    rw [phiTripleInner_eq_phiFinsetSum]
    exact phiFinsetSum_eq_zero_of_fsum_eq_zero h p
  · rw [IsFRightAngled_def]
    exact tendsto_nhds_unique (tendsto_phiTripleInner_boxTripleInner x y z)
      (tendsto_const_nhds.congr fun p ↦ (h p).symm)

/-- Every `ϝ`-right-angled triple `[x, y, z]` is Euclidean right-angled at `z`. -/
theorem euclidRightAngled_of_isFRightAngled {n : ℕ} {x y z : Fin n → ℝ}
    (h : IsFRightAngled x y z) :
    inner ℝ (WithLp.toLp 2 (x - z)) (WithLp.toLp 2 (y - z)) = 0 := by
  have h0 := (isFRightAngled_iff_forall_phi x y z).mp h 0
  rw [phiTripleInner_def, phiInner_def, realOddRoot_eq_zero_iff] at h0
  have hvec (u : Fin n → ℝ) : vecPhi 0 n (vecPhiSub 0 u z) = u - z := by
    ext i
    rw [vecPhi_apply, vecPhiSub_apply, phiSub_eq]
    apply realOddPow_injective 0
    rw [realOddPow_realOddRoot]
    simp [realOddPow_def]
  simpa only [hvec x, hvec y] using h0

private lemma card_filter_erase_one {α : Type*} [DecidableEq α] (u : α → ℝ) {T : Finset α}
    {x : α} (hx : x ∈ T) (v : ℝ) :
    (((T.erase x).filter fun i ↦ u i = v).card : ℤ) + (if u x = v then 1 else 0) =
      ((T.filter fun i ↦ u i = v).card : ℤ) := by
  classical
  have hcard : (T.filter fun i ↦ u i = v).card =
      ((T.erase x).filter fun i ↦ u i = v).card + (if u x = v then 1 else 0) := by
    nth_rw 1 [← Finset.insert_erase hx]; rw [Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  exact_mod_cast hcard.symm

private lemma card_filter_erase_pair {α : Type*} [DecidableEq α] (u : α → ℝ) {S : Finset α}
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hsum : u a + u b = 0)
    (hbal : ∀ c : ℝ, c ≠ 0 →
      (S.filter fun i ↦ u i = c).card = (S.filter fun i ↦ u i = -c).card)
    (c : ℝ) (hc : c ≠ 0) :
    (((S.erase a).erase b).filter fun i ↦ u i = c).card =
      (((S.erase a).erase b).filter fun i ↦ u i = -c).card := by
  have hbE : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsub (v : ℝ) : ((((S.erase a).erase b).filter fun i ↦ u i = v).card : ℤ) =
      ((S.filter fun i ↦ u i = v).card : ℤ) -
        ((if u a = v then 1 else 0) + (if u b = v then 1 else 0)) := by
    linarith [card_filter_erase_one u ha v, card_filter_erase_one u hbE v]
  have hub : u b = -u a := eq_neg_of_add_eq_zero_right hsum
  have hcnt : ((if u a = c then (1 : ℤ) else 0) + (if u b = c then 1 else 0)) =
      (if u a = -c then 1 else 0) + (if u b = -c then 1 else 0) := by
    rw [hub]; by_cases h1 : u a = c <;> by_cases h2 : u a = -c
    · exact absurd (by linarith : c = 0) hc
    · have hne : c ≠ -c := fun h ↦ hc (by linarith)
      simp [h1, hne, hne.symm]
    · have hne : c ≠ -c := fun h ↦ hc (by linarith)
      simp [h2, hne, hne.symm]
    · have h1' : -u a ≠ c := fun h ↦ h2 (by linarith)
      have h2' : -u a ≠ -c := fun h ↦ h1 (by linarith)
      simp [h1, h2, h1', h2']
  have hbalZ : ((S.filter fun i ↦ u i = c).card : ℤ) = (S.filter fun i ↦ u i = -c).card :=
    congrArg Nat.cast (hbal c hc)
  exact Nat.cast_injective (R := ℤ) (by rw [hsub c, hsub (-c), hbalZ, hcnt])

private lemma exists_zero_pair_partition_aux {α : Type*} (u : α → ℝ) :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      (∀ c : ℝ, c ≠ 0 →
        (S.filter fun i ↦ u i = c).card = (S.filter fun i ↦ u i = -c).card) →
      ∃ (L : List (Finset α)) (J : Finset α),
        L.length = S.card / 2 ∧ J.card = S.card % 2 ∧
        (∀ p ∈ L, p.card = 2 ∧ ∑ i ∈ p, u i = 0) ∧ (∀ j ∈ J, u j = 0) ∧
        L.Pairwise Disjoint ∧ (∀ p ∈ L, Disjoint p J) ∧
        (∀ p ∈ L, p ⊆ S) ∧ J ⊆ S ∧ (∀ a ∈ S, a ∈ J ∨ ∃ p ∈ L, a ∈ p) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hbal
    rcases k with _ | _ | m
    · rw [Finset.card_eq_zero.mp hk]
      exact ⟨[], ∅, by simp, by simp, by simp, by simp, List.Pairwise.nil, by simp, by simp,
        Finset.Subset.refl _, by simp⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
      have hua0 : u a = 0 := by
        by_contra hne
        have h1 := hbal (u a) hne
        have hf1 : ({a} : Finset α).filter (fun i ↦ u i = u a) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
          rintro rfl; rfl
        have hf2 : ({a} : Finset α).filter (fun i ↦ u i = -u a) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl h; exact hne (by linarith)
        rw [hf1, hf2] at h1; simp at h1
      exact ⟨[], {a}, by simp, by simp, by simp, fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hua0,
        List.Pairwise.nil, by simp, by simp, Finset.Subset.refl _, fun x hx ↦ Or.inl hx⟩
    · obtain ⟨a, b, ha, hb, hab, hsum⟩ :
          ∃ a b : α, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ u a + u b = 0 := by
        by_cases hex : ∃ a ∈ S, u a ≠ 0
        · obtain ⟨a, haS, ha0⟩ := hex
          have hc : 0 < (S.filter fun i ↦ u i = u a).card :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, rfl⟩⟩
          rw [hbal (u a) ha0] at hc
          obtain ⟨b, hbF⟩ := Finset.card_pos.mp hc
          obtain ⟨hbS, hbu⟩ := Finset.mem_filter.mp hbF
          exact ⟨a, b, haS, hbS, fun h ↦ ha0 (by linarith [h ▸ hbu]), by linarith⟩
        · push Not at hex
          obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hcard_ea : (S.erase a).card = m + 1 := by
            rw [Finset.card_erase_of_mem haS, hk]; omega
          obtain ⟨b, hbE⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
          obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hbE
          exact ⟨a, b, haS, hbS, hba.symm, by rw [hex a haS, hex b hbS, add_zero]⟩
      let S' := (S.erase a).erase b
      have hbE : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hcard' : S'.card = m := by
        rw [Finset.card_erase_of_mem hbE, Finset.card_erase_of_mem ha, hk]; omega
      obtain ⟨L', J', hlen, hJcard, hL', hJ', hPair, hDisjJ, hSubL, hSubJ, hCov⟩ :=
        ih m (by omega) S' hcard' (card_filter_erase_pair u ha hb hab hsum hbal)
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have haS' : a ∉ S' := fun h ↦ Finset.notMem_erase a S (Finset.erase_subset b _ h)
      have hbS' : b ∉ S' := Finset.notMem_erase b (S.erase a)
      refine ⟨{a, b} :: L', J', ?_, ?_, ?_, hJ', ?_, ?_, ?_, hSubJ.trans hS'_sub, ?_⟩
      · rw [List.length_cons, hlen, hk, hcard']; omega
      · rw [hJcard, hk, hcard']; omega
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Finset.card_pair hab, by rw [Finset.sum_pair hab, hsum]⟩
        · exact hL' p hp'
      · refine List.Pairwise.cons (fun p hp ↦ Finset.disjoint_left.mpr fun x hx hxp ↦ ?_) hPair
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact haS' (hSubL p hp hxp)
        · exact hbS' (hSubL p hp (Finset.mem_singleton.mp hxb ▸ hxp))
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.disjoint_left.mpr fun x hx hxJ ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact haS' (hSubJ hxJ)
            · exact hbS' (hSubJ (Finset.mem_singleton.mp hxb ▸ hxJ))
        · exact hDisjJ p hp'
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
        · exact (hSubL p hp').trans hS'_sub
      · intro x hxS
        by_cases hxa : x = a
        · subst hxa; exact Or.inr ⟨{x, b}, List.mem_cons_self, Finset.mem_insert_self x {b}⟩
        · by_cases hxb : x = b
          · subst hxb; exact Or.inr ⟨{a, x}, List.mem_cons_self,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩
          · rcases hCov x (Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩) with
              hxJ | ⟨p, hp, hxp⟩
            · exact Or.inl hxJ
            · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hxp⟩

/-- Coordinate-pair decomposition of `[x, y, 0]` when it is `ϝ`-right-angled at `0`: `[n]`
partitions into `⌊n / 2⌋` two-element coordinate pairs `I k` on which the projected vectors are
Euclidean orthogonal, plus a remainder `J` of size `n % 2` where `x j * y j = 0`. -/
theorem exists_pair_partition_of_isFRightAngled_zero {n : ℕ} {x y : Fin n → ℝ}
    (hxy : IsFRightAngled x y 0) :
    ∃ (I : Fin (n / 2) → Finset (Fin n)) (J : Finset (Fin n)),
      (∀ k, (I k).card = 2) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) ∧
      (∀ k, Disjoint (I k) J) ∧
      (Finset.univ.biUnion I) ∪ J = Finset.univ ∧
      J.card = n % 2 ∧
      (∀ k, inner ℝ (WithLp.toLp 2 (fun i ↦ if i ∈ I k then x i else 0))
        (WithLp.toLp 2 (fun i ↦ if i ∈ I k then y i else 0)) = 0) ∧
      (∀ j ∈ J, x j * y j = 0) := by
  let u : Fin n → ℝ := fun i ↦ x i * y i
  have hres : residualIndices Finset.univ u = ∅ := by
    rw [isFRightAngled_zero_iff, fOrthogonal_def, boxInner_def] at hxy
    exact fsum_eq_zero_iff_residualIndices_eq_empty.mp hxy
  have hbal : ∀ c : ℝ, c ≠ 0 →
      (Finset.univ.filter fun i ↦ u i = c).card =
        (Finset.univ.filter fun i ↦ u i = -c).card := by
    classical
    intro c _
    have hcnt0 (v : ℝ) : (∃ i : Fin n, u i = v) → symmCount Finset.univ u v = 0 := by
      rintro ⟨i, rfl⟩; by_contra hne
      exact Finset.notMem_empty i (hres ▸ mem_residualIndices.mpr ⟨Finset.mem_univ i, hne⟩)
    by_cases h1 : ∃ i : Fin n, u i = c
    · have hsc := hcnt0 c h1; rw [symmCount_def] at hsc; convert Int.ofNat.inj (sub_eq_zero.mp hsc)
    · by_cases h2 : ∃ i : Fin n, u i = -c
      · have hsc := hcnt0 (-c) h2; rw [symmCount_neg, neg_eq_zero, symmCount_def] at hsc
        convert Int.ofNat.inj (sub_eq_zero.mp hsc)
      · rw [Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ h1 ⟨i, hi⟩,
          Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ h2 ⟨i, hi⟩]
  obtain ⟨L, J, hlen, hJcard, hL, hJ, hPair, hDisjJ, _, _, hCov⟩ :=
    exists_zero_pair_partition_aux u n Finset.univ (Finset.card_fin n) hbal
  rw [Finset.card_fin] at hlen hJcard
  let I : Fin (n / 2) → Finset (Fin n) := fun k ↦ L[k.1]'(lt_of_lt_of_eq k.2 hlen.symm)
  refine ⟨I, J, fun k ↦ (hL _ (List.getElem_mem _)).1, ?_, fun k ↦ hDisjJ _ (List.getElem_mem _),
    ?_, hJcard, ?_, hJ⟩
  · intro k₁ k₂ hne
    have hPairGet := List.pairwise_iff_getElem.mp hPair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hPairGet k₁.1 k₂.1 (lt_of_lt_of_eq k₁.2 hlen.symm)
        (lt_of_lt_of_eq k₂.2 hlen.symm) hlt
    · exact (hPairGet k₂.1 k₁.1 (lt_of_lt_of_eq k₂.2 hlen.symm)
        (lt_of_lt_of_eq k₁.2 hlen.symm) hgt).symm
  · ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases hCov i (Finset.mem_univ i) with hiJ | ⟨p, hpL, hip⟩
    · exact Or.inr hiJ
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hpL
      exact Or.inl ⟨⟨m, lt_of_lt_of_eq hm hlen⟩, hip⟩
  · intro k; rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hterm (i : Fin n) :
        (if i ∈ I k then y i else 0) * (if i ∈ I k then x i else 0) =
          if i ∈ I k then u i else 0 := by split_ifs <;> simp [u, mul_comm]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    exact (hL _ (List.getElem_mem _)).2

/-- In `ℝ²`, `[x, y, 0]` is `ϝ`-right-angled at `0` iff `x` and `y` are Euclidean orthogonal. -/
theorem isFRightAngled_zero_fin2_iff (x y : Fin 2 → ℝ) :
    IsFRightAngled x y 0 ↔ inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = 0 := by
  refine ⟨fun h ↦ by simpa using euclidRightAngled_of_isFRightAngled h, fun h ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  rw [isFRightAngled_zero_iff, fOrthogonal_def, boxInner_def,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
    fsum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have heq : x 1 * y 1 = -(x 0 * y 0) := by linarith
  rw [heq, boxplus_neg_self]

/-- Corollary in `ℝ²`: Euclidean orthogonality at `0` implies `φ_p`-right-angledness for all `p`.
-/
theorem forall_phiTripleInner_zero_fin2_of_euclid {x y : Fin 2 → ℝ}
    (h : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = 0) (p : ℕ) :
    phiTripleInner p x y 0 = 0 :=
  (isFRightAngled_iff_forall_phi x y 0).mp ((isFRightAngled_zero_fin2_iff x y).mpr h) p

/-- Idempotent Pythagorean Theorem (finite `p`): if `[x, y, z]` is `ϝ`-right-angled at `z`, then
`d_{φ_p}(x, y)^2 = d_{φ_p}(x, z)^2 ⊕_p d_{φ_p}(y, z)^2` for all `p : ℕ`. -/
theorem phiDist_sq_add_of_isFRightAngled {n : ℕ} {x y z : Fin n → ℝ}
    (h : IsFRightAngled x y z) (p : ℕ) :
    phiDist p x y ^ 2 = phiAdd p (phiDist p x z ^ 2) (phiDist p y z ^ 2) := by
  have hp : phiTripleInner p x y z = 0 := (isFRightAngled_iff_forall_phi x y z).mp h p
  rw [phiTripleInner_def, phiInner_def, realOddRoot_eq_zero_iff] at hp
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (vecPhi p n x)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (vecPhi p n y)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (vecPhi p n z)
  have hsub (a : Fin n → ℝ) :
      WithLp.toLp 2 (vecPhi p n (vecPhiSub p a z)) = WithLp.toLp 2 (vecPhi p n a) - w := by
    ext i; simp [w, phiSub_eq]
  rw [hsub x, hsub y] at hp
  have horth : inner ℝ (u - w) (w - v) = 0 := by rw [← neg_sub v w, inner_neg_right, hp, neg_zero]
  have heuc : ‖u - v‖ ^ 2 = ‖u - w‖ ^ 2 + ‖v - w‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u - w) (w - v) horth
    rw [sub_add_sub_cancel, norm_sub_rev w v] at hadd
    simpa only [sq] using hadd
  have hnorm_sq (a b : Fin n → ℝ) :
      phiDist p a b ^ 2 = realOddRoot p ‖WithLp.toLp 2 (vecPhi p n a) -
        WithLp.toLp 2 (vecPhi p n b)‖ ^ 2 := by
    rw [phiDist_def, phiNorm_def]; congr 3; ext i; simp [phiSub_eq]
  rw [hnorm_sq x y, hnorm_sq x z, hnorm_sq y z]
  apply realOddPow_injective p
  simp only [realOddPow_phiAdd, realOddPow_pow, realOddPow_realOddRoot]
  exact heuc

/-- Idempotent Pythagorean Theorem (limit): if `[x, y, z]` is `ϝ`-right-angled at `z`, then
`d_⊞(x, y) = max (d_⊞(x, z)) (d_⊞(y, z))`. -/
theorem boxDist_eq_max_of_isFRightAngled {n : ℕ} {x y z : Fin n → ℝ}
    (h : IsFRightAngled x y z) :
    boxDist x y = max (boxDist x z) (boxDist y z) := by
  have hlim_l : Tendsto (fun p ↦ phiDist p x y ^ 2) atTop (𝓝 (boxDist x y ^ 2)) :=
    (tendsto_phiDist_boxDist x y).pow 2
  have hlim_r : Tendsto (fun p ↦ phiAdd p (phiDist p x z ^ 2) (phiDist p y z ^ 2)) atTop
      (𝓝 (max (boxDist x z ^ 2) (boxDist y z ^ 2))) :=
    tendsto_phiAdd_max_of_nonneg (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      ((tendsto_phiDist_boxDist x z).pow 2) ((tendsto_phiDist_boxDist y z).pow 2)
  have hsq : boxDist x y ^ 2 = max (boxDist x z ^ 2) (boxDist y z ^ 2) :=
    tendsto_nhds_unique hlim_l (hlim_r.congr fun p ↦ (phiDist_sq_add_of_isFRightAngled h p).symm)
  have hmax_sq : max (boxDist x z ^ 2) (boxDist y z ^ 2) = max (boxDist x z) (boxDist y z) ^ 2 := by
    rcases le_total (boxDist x z) (boxDist y z) with hle | hle
    · rw [max_eq_right (pow_le_pow_left₀ (boxDist_nonneg _ _) hle 2), max_eq_right hle]
    · rw [max_eq_left (pow_le_pow_left₀ (boxDist_nonneg _ _) hle 2), max_eq_left hle]
  rw [hmax_sq] at hsq
  exact (sq_eq_sq₀ (boxDist_nonneg _ _) (le_max_of_le_left (boxDist_nonneg _ _))).mp hsq

end Orthogonality

/-! ### Cosine, Sine in Limit, and Unit Square Parametrization -/

section TrigAndSquare

local instance instFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 2) :=
  Complex.finrank_real_complex_fact

/-- The `φ_p`-pseudo-cosine `cos_p(x, y) = ⟨x, y⟩_p / (‖x‖_{φ_p} ‖y‖_{φ_p})`. -/
noncomputable def phiCos (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  phiInner p x y / (phiNorm p x * phiNorm p y)
theorem phiCos_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiCos p x y = phiInner p x y / (phiNorm p x * phiNorm p y) := rfl

/-- The pseudo `ϝ`-cosine `cos_∞(x, y) = ⟨x, y⟩_∞ / (‖x‖ ‖y‖)`. -/
noncomputable def boxCos {n : ℕ} (x y : Fin n → ℝ) : ℝ := boxInner x y / (‖x‖ * ‖y‖)
theorem boxCos_def {n : ℕ} (x y : Fin n → ℝ) : boxCos x y = boxInner x y / (‖x‖ * ‖y‖) := rfl

/-- Convergence `cos_p(x, y) → cos_∞(x, y)` as `p → ∞` for nonzero vectors `x, y`. -/
theorem tendsto_phiCos_boxCos {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun p ↦ phiCos p x y) atTop (𝓝 (boxCos x y)) := by
  simp only [phiCos_def, boxCos_def]
  exact (tendsto_phiInner_boxInner x y).div
    ((tendsto_phiNorm_norm x).mul (tendsto_phiNorm_norm y))
    (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy))

/-- The `φ_p`-sine `sin_p(x, y) = |x, y|_p / (‖x‖_{φ_p} ‖y‖_{φ_p})` for `x, y : Fin 2 → ℝ`. -/
noncomputable def phiSin (p : ℕ) (x y : Fin 2 → ℝ) : ℝ :=
  phiDet p (Matrix.of ![x, y]) / (phiNorm p x * phiNorm p y)
theorem phiSin_def (p : ℕ) (x y : Fin 2 → ℝ) :
    phiSin p x y = phiDet p (Matrix.of ![x, y]) / (phiNorm p x * phiNorm p y) := rfl

/-- The limit sine `sin_∞(x, y) = |x, y|_∞ / (‖x‖ ‖y‖)` for `x, y : Fin 2 → ℝ`. -/
noncomputable def boxSin (x y : Fin 2 → ℝ) : ℝ :=
  boxDet (Matrix.of ![x, y]) / (‖x‖ * ‖y‖)
theorem boxSin_def (x y : Fin 2 → ℝ) : boxSin x y = boxDet (Matrix.of ![x, y]) / (‖x‖ * ‖y‖) := rfl

theorem boxSin_eq_boxminus_div_max (x y : Fin 2 → ℝ) :
    boxSin x y = boxminus (x 0 * y 1) (x 1 * y 0) / (max |x 0| |x 1| * max |y 0| |y 1|) := by
  rw [boxSin_def, boxDet_fin_two, norm_fin2_eq_max x, norm_fin2_eq_max y]; rfl

/-- Convergence `sin_p(x, y) → sin_∞(x, y)` as `p → ∞` for nonzero vectors `x, y : Fin 2 → ℝ`. -/
theorem tendsto_phiSin_boxSin {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun p ↦ phiSin p x y) atTop (𝓝 (boxSin x y)) := by
  simp only [phiSin_def, boxSin_def]
  exact (tendsto_phiDet_boxDet (Matrix.of ![x, y])).div
    ((tendsto_phiNorm_norm x).mul (tendsto_phiNorm_norm y))
    (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy))

/-- Canonical identification of `Fin 2 → ℝ` with `ℂ`. -/
def vec2ToComplex (x : Fin 2 → ℝ) : ℂ := ⟨x 0, x 1⟩
theorem vec2ToComplex_def (x : Fin 2 → ℝ) : vec2ToComplex x = ⟨x 0, x 1⟩ := rfl
@[simp, grind =] theorem vec2ToComplex_re (x : Fin 2 → ℝ) : (vec2ToComplex x).re = x 0 := rfl
@[simp, grind =] theorem vec2ToComplex_im (x : Fin 2 → ℝ) : (vec2ToComplex x).im = x 1 := rfl

theorem vec2ToComplex_eq_zero_iff {x : Fin 2 → ℝ} : vec2ToComplex x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; apply Complex.ext <;> simp⟩
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem norm_vec2ToComplex_eq_l2 (x : Fin 2 → ℝ) :
    ‖vec2ToComplex x‖ = ‖WithLp.toLp 2 x‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [vec2ToComplex_re, vec2ToComplex_im, Real.norm_eq_abs, sq, abs_mul_abs_self]

theorem det_matrix_of_vec2_eq_areaForm (x y : Fin 2 → ℝ) :
    (Matrix.of ![x, y]).det =
      Complex.orientation.areaForm (vec2ToComplex x) (vec2ToComplex y) := by
  rw [Matrix.det_fin_two, Complex.areaForm]
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, vec2ToComplex_re, vec2ToComplex_im]
  ring

theorem areaForm_vec2ToComplex_eq_norm_mul_sin_oangle (u v : ℂ) :
    Complex.orientation.areaForm u v =
      ‖u‖ * ‖v‖ * Real.Angle.sin (Complex.orientation.oangle u v) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have huv : starRingEnd ℂ u * v ≠ 0 := mul_ne_zero (star_ne_zero.mpr hu) hv
  rw [Complex.oangle, Real.Angle.sin_coe, Complex.sin_arg, norm_mul, Complex.norm_conj,
    Complex.areaForm]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

/-- Representation `cos_p(x, y) = φ_p⁻¹(cos(∠(φ_p(x), φ_p(y))))`. -/
theorem phiCos_eq_realOddRoot_cos_angle (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiCos p x y = realOddRoot p (Real.cos (InnerProductGeometry.angle
      (WithLp.toLp 2 (vecPhi p n x)) (WithLp.toLp 2 (vecPhi p n y)))) := by
  rw [InnerProductGeometry.cos_angle, realOddRoot_div, realOddRoot_mul, phiCos_def,
    phiInner_def, phiNorm_def, phiNorm_def]

/-- Representation `sin_p(x, y) = φ_p⁻¹(sin(oangle(φ_p(x), φ_p(y))))` in `ℝ²`. -/
theorem phiSin_eq_realOddRoot_sin_oangle (p : ℕ) (x y : Fin 2 → ℝ) :
    phiSin p x y = realOddRoot p (Real.Angle.sin (Complex.orientation.oangle
      (vec2ToComplex (vecPhi p 2 x)) (vec2ToComplex (vecPhi p 2 y)))) := by
  let u := vec2ToComplex (vecPhi p 2 x)
  let v := vec2ToComplex (vecPhi p 2 y)
  rw [phiSin_def, phiDet_def, phiNorm_def, phiNorm_def, ← realOddRoot_mul, ← realOddRoot_div]
  congr 1
  have hmat : matPhi p (Matrix.of ![x, y]) = Matrix.of ![vecPhi p 2 x, vecPhi p 2 y] := by
    ext i j; fin_cases i <;> simp [matPhi_apply]
  rw [hmat, det_matrix_of_vec2_eq_areaForm, ← norm_vec2ToComplex_eq_l2, ← norm_vec2ToComplex_eq_l2]
  change Complex.orientation.areaForm u v / (‖u‖ * ‖v‖) =
    Real.Angle.sin (Complex.orientation.oangle u v)
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  rw [areaForm_vec2ToComplex_eq_norm_mul_sin_oangle u v]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

/-- Lemma `trigo`: fundamental `φ_p`- and `ϝ`-trigonometric identities on `Fin 2 → ℝ`. -/
theorem trigo (p : ℕ) {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (phiCos p x y = realOddRoot p (Real.cos (InnerProductGeometry.angle
        (WithLp.toLp 2 (vecPhi p 2 x)) (WithLp.toLp 2 (vecPhi p 2 y)))) ∧
      phiSin p x y = realOddRoot p (Real.Angle.sin (Complex.orientation.oangle
        (vec2ToComplex (vecPhi p 2 x)) (vec2ToComplex (vecPhi p 2 y))))) ∧
    phiAdd p (phiCos p x y ^ 2) (phiSin p x y ^ 2) = 1 ∧
    max |boxCos x y| |boxSin x y| = 1 := by
  have hpyth (q : ℕ) : phiAdd q (phiCos q x y ^ 2) (phiSin q x y ^ 2) = 1 := by
    have hxq : vec2ToComplex (vecPhi q 2 x) ≠ 0 := fun h0 ↦ hx <| by
      have hvp := vec2ToComplex_eq_zero_iff.mp h0
      exact funext fun i ↦ (realOddPow_eq_zero_iff q).mp (congrFun hvp i)
    have hyq : vec2ToComplex (vecPhi q 2 y) ≠ 0 := fun h0 ↦ hy <| by
      have hvp := vec2ToComplex_eq_zero_iff.mp h0
      exact funext fun i ↦ (realOddPow_eq_zero_iff q).mp (congrFun hvp i)
    have hcos_eq :
        Real.cos (InnerProductGeometry.angle (WithLp.toLp 2 (vecPhi q 2 x))
          (WithLp.toLp 2 (vecPhi q 2 y))) =
        Real.Angle.cos (Complex.orientation.oangle (vec2ToComplex (vecPhi q 2 x))
          (vec2ToComplex (vecPhi q 2 y))) := by
      rw [Complex.orientation.cos_oangle_eq_inner_div_norm_mul_norm hxq hyq,
        InnerProductGeometry.cos_angle, norm_vec2ToComplex_eq_l2, norm_vec2ToComplex_eq_l2]
      congr 1
      simp only [PiLp.inner_apply, Complex.inner, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im, vec2ToComplex_re,
        vec2ToComplex_im]
      ring
    apply realOddPow_injective q
    rw [realOddPow_phiAdd, realOddPow_one, phiCos_eq_realOddRoot_cos_angle,
      phiSin_eq_realOddRoot_sin_oangle, realOddPow_pow, realOddPow_pow, realOddPow_realOddRoot,
      realOddPow_realOddRoot, hcos_eq, Real.Angle.cos_sq_add_sin_sq]
  have hlim_sq : max (boxCos x y ^ 2) (boxSin x y ^ 2) = 1 := tendsto_nhds_unique
    (tendsto_phiAdd_max_of_nonneg (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      ((tendsto_phiCos_boxCos hx hy).pow 2) ((tendsto_phiSin_boxSin hx hy).pow 2))
    (tendsto_const_nhds.congr fun q ↦ (hpyth q).symm)
  have hmax : max |boxCos x y| |boxSin x y| = 1 := by
    have hsq_eq : (max |boxCos x y| |boxSin x y|) ^ 2 = 1 := by
      rw [← hlim_sq]
      rcases le_total |boxCos x y| |boxSin x y| with hle | hle
      · have hsq : boxCos x y ^ 2 ≤ boxSin x y ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [max_eq_right hle, sq_abs, max_eq_right hsq]
      · have hsq : boxSin x y ^ 2 ≤ boxCos x y ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [max_eq_left hle, sq_abs, max_eq_left hsq]
    exact (sq_eq_one_iff.mp hsq_eq).resolve_right (by
      linarith [abs_nonneg (boxCos x y), le_max_left |boxCos x y| |boxSin x y|])
  exact ⟨⟨phiCos_eq_realOddRoot_cos_angle p x y, phiSin_eq_realOddRoot_sin_oangle p x y⟩,
    hpyth p, hmax⟩

theorem phiCos_sq_phiAdd_phiSin_sq (p : ℕ) {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    phiAdd p (phiCos p x y ^ 2) (phiSin p x y ^ 2) = 1 := (trigo p hx hy).2.1

theorem max_abs_boxCos_abs_boxSin {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    max |boxCos x y| |boxSin x y| = 1 := (trigo 0 hx hy).2.2

/-- The Chebyshev unit circle `C_∞(0, 1] = {x : Fin 2 → ℝ | ‖x‖ = 1}` (the unit square). -/
def unitSquare : Set (Fin 2 → ℝ) := {x | ‖x‖ = 1}
theorem unitSquare_def : unitSquare = {x : Fin 2 → ℝ | ‖x‖ = 1} := rfl
@[simp, grind =] theorem mem_unitSquare_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare ↔ max |x 0| |x 1| = 1 := by
  rw [unitSquare_def, Set.mem_ofPred_eq, norm_fin2_eq_max]

theorem ne_zero_of_mem_unitSquare {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) : x ≠ 0 := fun h0 ↦ by
  rw [unitSquare_def, Set.mem_ofPred_eq, h0, norm_zero] at hx; norm_num at hx

/-- The first standard basis vector `e₁ = (1, 0)` in `ℝ²`. -/
def e1Vec : Fin 2 → ℝ := ![1, 0]
theorem e1Vec_def : e1Vec = ![1, 0] := rfl
@[simp, grind =] theorem norm_e1Vec : ‖e1Vec‖ = 1 := by rw [norm_fin2_eq_max, e1Vec_def]; norm_num
theorem e1Vec_ne_zero : e1Vec ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e1Vec_def] at this
theorem e1Vec_mem_unitSquare : e1Vec ∈ unitSquare := by simp [e1Vec_def]

/-- Vertex `a = (1, 0)` of `C_∞(0, 1]`. -/
def sqPtA : Fin 2 → ℝ := ![1, 0]
/-- Vertex `b = (1, 1)` of `C_∞(0, 1]`. -/
def sqPtB : Fin 2 → ℝ := ![1, 1]
/-- Vertex `c = (0, 1)` of `C_∞(0, 1]`. -/
def sqPtC : Fin 2 → ℝ := ![0, 1]
/-- Vertex `d = (-1, 1)` of `C_∞(0, 1]`. -/
def sqPtD : Fin 2 → ℝ := ![-1, 1]
/-- Vertex `e = (-1, 0)` of `C_∞(0, 1]`. -/
def sqPtE : Fin 2 → ℝ := ![-1, 0]
/-- Vertex `f = (-1, -1)` of `C_∞(0, 1]`. -/
def sqPtF : Fin 2 → ℝ := ![-1, -1]
/-- Vertex `g = (0, -1)` of `C_∞(0, 1]`. -/
def sqPtG : Fin 2 → ℝ := ![0, -1]
/-- Vertex `h = (1, -1)` of `C_∞(0, 1]`. -/
def sqPtH : Fin 2 → ℝ := ![1, -1]

/-- Arc-length parametrization `α : C_∞(0, 1] → [0, 8)` traversing the unit square counterclockwise
starting from `a = (1, 0)`. -/
noncomputable def alphaMap (x : Fin 2 → ℝ) : ℝ :=
  if x 0 = 1 ∧ 0 ≤ x 1 then x 1 else if x 1 = 1 then 2 - x 0
  else if x 0 = -1 then 4 - x 1 else if x 1 = -1 then 6 + x 0 else 8 + x 1
theorem alphaMap_def (x : Fin 2 → ℝ) : alphaMap x =
    if x 0 = 1 ∧ 0 ≤ x 1 then x 1 else if x 1 = 1 then 2 - x 0
    else if x 0 = -1 then 4 - x 1 else if x 1 = -1 then 6 + x 0 else 8 + x 1 := rfl
/-- Inverse parametrization `α⁻¹ : [0, 8] → C_∞(0, 1]` mapping perimeter angle `θ` onto the unit
square. -/
noncomputable def alphaInv (θ : ℝ) : Fin 2 → ℝ :=
  if θ ≤ 1 then ![1, θ] else if θ ≤ 3 then ![2 - θ, 1]
  else if θ ≤ 5 then ![-1, 4 - θ] else if θ ≤ 7 then ![θ - 6, -1] else ![1, θ - 8]
theorem alphaInv_def (θ : ℝ) : alphaInv θ =
    if θ ≤ 1 then ![1, θ] else if θ ≤ 3 then ![2 - θ, 1]
    else if θ ≤ 5 then ![-1, 4 - θ] else if θ ≤ 7 then ![θ - 6, -1] else ![1, θ - 8] := rfl
@[simp, grind =] theorem alphaMap_sqPtA : alphaMap sqPtA = 0 := by norm_num [alphaMap_def, sqPtA]
@[simp, grind =] theorem alphaMap_sqPtB : alphaMap sqPtB = 1 := by norm_num [alphaMap_def, sqPtB]
@[simp, grind =] theorem alphaMap_sqPtC : alphaMap sqPtC = 2 := by norm_num [alphaMap_def, sqPtC]
@[simp, grind =] theorem alphaMap_sqPtD : alphaMap sqPtD = 3 := by norm_num [alphaMap_def, sqPtD]
@[simp, grind =] theorem alphaMap_sqPtE : alphaMap sqPtE = 4 := by norm_num [alphaMap_def, sqPtE]
@[simp, grind =] theorem alphaMap_sqPtF : alphaMap sqPtF = 5 := by norm_num [alphaMap_def, sqPtF]
@[simp, grind =] theorem alphaMap_sqPtG : alphaMap sqPtG = 6 := by norm_num [alphaMap_def, sqPtG]
@[simp, grind =] theorem alphaMap_sqPtH : alphaMap sqPtH = 7 := by norm_num [alphaMap_def, sqPtH]

private lemma alphaInv_cases (θ : ℝ) :
    (θ ≤ 1 ∧ alphaInv θ = ![1, θ]) ∨
    (1 < θ ∧ θ ≤ 3 ∧ alphaInv θ = ![2 - θ, 1]) ∨
    (3 < θ ∧ θ ≤ 5 ∧ alphaInv θ = ![-1, 4 - θ]) ∨
    (5 < θ ∧ θ ≤ 7 ∧ alphaInv θ = ![θ - 6, -1]) ∨
    (7 < θ ∧ alphaInv θ = ![1, θ - 8]) := by
  rw [alphaInv_def]
  by_cases h1 : θ ≤ 1
  · exact Or.inl ⟨h1, ite_eq_left_iff.mpr fun h ↦ absurd h1 h⟩
  · by_cases h3 : θ ≤ 3
    · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h3, by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h3 h]⟩)
    · by_cases h5 : θ ≤ 5
      · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h3, h5, by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h3,
            ite_eq_left_iff.mpr fun h ↦ absurd h5 h]⟩))
      · by_cases h7 : θ ≤ 7
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h5, h7, by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h3,
              ite_eq_right_iff.mpr fun h ↦ absurd h h5,
              ite_eq_left_iff.mpr fun h ↦ absurd h7 h]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨lt_of_not_ge h7, by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h3,
              ite_eq_right_iff.mpr fun h ↦ absurd h h5,
              ite_eq_right_iff.mpr fun h ↦ absurd h h7]⟩)))

/-- Image of `[0, 8]` under `alphaInv` lies in `unitSquare`. -/
theorem alphaInv_mem_unitSquare {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 8) :
    alphaInv θ ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  rcases alphaInv_cases θ with ⟨h1, heq⟩ | ⟨_, h3, heq⟩ | ⟨_, h5, heq⟩ | ⟨_, h7, heq⟩ |
      ⟨h7, heq⟩ <;> rw [heq] <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        abs_one, abs_neg]
  · exact max_eq_left (abs_le.mpr ⟨by linarith [hθ.1], by linarith⟩)
  · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith [hθ.2]⟩)

private lemma unitSquare_cases {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) :
    (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨ (x 1 = 1 ∧ -1 ≤ x 0 ∧ x 0 < 1) ∨
    (x 0 = -1 ∧ -1 ≤ x 1 ∧ x 1 < 1) ∨ (x 1 = -1 ∧ -1 < x 0 ∧ x 0 ≤ 1) ∨
    (x 0 = 1 ∧ -1 < x 1 ∧ x 1 < 0) := by
  rw [mem_unitSquare_iff] at hx
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := abs_le.mp (le_max_left _ _ |>.trans hx.le)
  have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := abs_le.mp (le_max_right _ _ |>.trans hx.le)
  rcases max_choice |x 0| |x 1| with hm | hm <;> rw [hx] at hm <;>
    rcases (abs_eq zero_le_one).mp hm.symm with h | h
  · by_cases hx1nn : 0 ≤ x 1
    · exact Or.inl ⟨h, hx1nn, hx1.2⟩
    · push Not at hx1nn
      by_cases hx1neg : x 1 = -1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1neg, by linarith, hx0.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, lt_of_le_of_ne hx1.1 (Ne.symm hx1neg), hx1nn⟩)))
  · by_cases hx1one : x 1 = 1
    · exact Or.inr (Or.inl ⟨hx1one, hx0.1, by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hx1.1, lt_of_le_of_ne hx1.2 hx1one⟩))
  · by_cases hx0one : x 0 = 1
    · exact Or.inl ⟨hx0one, by linarith, hx1.2⟩
    · exact Or.inr (Or.inl ⟨h, hx0.1, lt_of_le_of_ne hx0.2 hx0one⟩)
  · by_cases hx0neg : x 0 = -1
    · exact Or.inr (Or.inr (Or.inl ⟨hx0neg, hx1.1, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, lt_of_le_of_ne hx0.1 (Ne.symm hx0neg), hx0.2⟩)))

private lemma alphaMap_cases {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) :
    (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ alphaMap x = x 1) ∨
    (x 1 = 1 ∧ -1 ≤ x 0 ∧ x 0 < 1 ∧ alphaMap x = 2 - x 0) ∨
    (x 0 = -1 ∧ -1 ≤ x 1 ∧ x 1 < 1 ∧ alphaMap x = 4 - x 1) ∨
    (x 1 = -1 ∧ -1 < x 0 ∧ x 0 ≤ 1 ∧ alphaMap x = 6 + x 0) ∨
    (x 0 = 1 ∧ -1 < x 1 ∧ x 1 < 0 ∧ alphaMap x = 8 + x 1) := by
  rw [alphaMap_def]
  rcases unitSquare_cases hx with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0, h1, h2, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, h1⟩ h⟩
  · exact Or.inr (Or.inl ⟨h0, h1, h2, by
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, by
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, by
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, by
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith]⟩)))

theorem alphaMap_mem_Ico {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) : alphaMap x ∈ Ico (0 : ℝ) 8 := by
  rcases alphaMap_cases hx with ⟨_, h1, h2, heq⟩ | ⟨_, h1, h2, heq⟩ | ⟨_, h1, h2, heq⟩ |
      ⟨_, h1, h2, heq⟩ | ⟨_, h1, h2, heq⟩ <;> rw [heq] <;> exact ⟨by linarith, by linarith⟩

theorem alphaMap_alphaInv {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 8) : alphaMap (alphaInv θ) = θ := by
  have hx := alphaInv_mem_unitSquare (Ico_subset_Icc_self hθ)
  rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
      ⟨_, heq⟩ <;>
    rcases alphaMap_cases hx with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ |
        ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;>
    rw [heq] at * <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at * <;>
    linarith [hθ.1, hθ.2]

theorem alphaInv_alphaMap {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) : alphaInv (alphaMap x) = x := by
  rcases alphaMap_cases hx with ⟨h0, h1, h2, heq⟩ | ⟨h0, h1, h2, heq⟩ | ⟨h0, h1, h2, heq⟩ |
      ⟨h0, h1, h2, heq⟩ | ⟨h0, h1, h2, heq⟩ <;> rw [heq, alphaInv_def]
  · rw [ite_eq_left_iff.mpr fun h ↦ by linarith]
    ext i; fin_cases i <;> simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ by linarith]
    ext i; fin_cases i <;> simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_left_iff.mpr fun h ↦ by linarith]
    ext i; fin_cases i <;> simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ by linarith]
    ext i; fin_cases i <;> simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]
    ext i; fin_cases i <;> simp [h0]

/-- `alphaMap` is a bijection from `unitSquare` onto `Ico 0 8` with inverse `alphaInv`. -/
theorem bijOn_alphaMap : Set.BijOn alphaMap unitSquare (Ico (0 : ℝ) 8) :=
  ⟨fun _ hx ↦ alphaMap_mem_Ico hx,
    fun _ hx _ hy hxy ↦ by rw [← alphaInv_alphaMap hx, ← alphaInv_alphaMap hy, hxy],
    fun θ hθ ↦ ⟨alphaInv θ, alphaInv_mem_unitSquare (Ico_subset_Icc_self hθ), alphaMap_alphaInv hθ⟩⟩

/-- `alphaInv` is a bijection from `Ico 0 8` onto `unitSquare`. -/
theorem bijOn_alphaInv : Set.BijOn alphaInv (Ico (0 : ℝ) 8) unitSquare :=
  ⟨fun _ hθ ↦ alphaInv_mem_unitSquare (Ico_subset_Icc_self hθ),
    fun _ h1 _ h2 h ↦ by rw [← alphaMap_alphaInv h1, ← alphaMap_alphaInv h2, h],
    fun x hx ↦ ⟨alphaMap x, alphaMap_mem_Ico hx, alphaInv_alphaMap hx⟩⟩

private lemma mem_segment_fin2_vert {c p q : ℝ} (hpq : p < q) (x : Fin 2 → ℝ) :
    x ∈ segment ℝ (![c, p] : Fin 2 → ℝ) ![c, q] ↔ x 0 = c ∧ p ≤ x 1 ∧ x 1 ≤ q := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination hab * c,
      by linarith [show a * p + b * q = p + b * (q - p) by linear_combination hab * p,
        mul_nonneg hb (sub_nonneg.mpr hpq.le)],
      by linarith [show a * p + b * q = q - a * (q - p) by linear_combination hab * q,
        mul_nonneg ha (sub_nonneg.mpr hpq.le)]⟩
  · rintro ⟨hx0, hp, hq⟩
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
    refine ⟨(q - x 1) / (q - p), (x 1 - p) / (q - p), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp [hne]; ring, ?_⟩
    ext i; fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, hx0]
      field_simp [hne]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hne]; ring

private lemma mem_segment_fin2_horiz {c p q : ℝ} (hpq : p < q) (x : Fin 2 → ℝ) :
    x ∈ segment ℝ (![p, c] : Fin 2 → ℝ) ![q, c] ↔ x 1 = c ∧ p ≤ x 0 ∧ x 0 ≤ q := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination hab * c,
      by linarith [show a * p + b * q = p + b * (q - p) by linear_combination hab * p,
        mul_nonneg hb (sub_nonneg.mpr hpq.le)],
      by linarith [show a * p + b * q = q - a * (q - p) by linear_combination hab * q,
        mul_nonneg ha (sub_nonneg.mpr hpq.le)]⟩
  · rintro ⟨hx1, hp, hq⟩
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
    refine ⟨(q - x 0) / (q - p), (x 0 - p) / (q - p), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp [hne]; ring, ?_⟩
    ext i; fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp [hne]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, hx1]
      field_simp [hne]; ring

/-- Equality `C_∞(0, 1] = C_⊞(0, 1]` of the Chebyshev and `d_⊞` unit spheres (Eq. 1522). -/
theorem unitSquare_eq_boxDist_sphere :
    unitSquare = {x : Fin 2 → ℝ | boxDist 0 x = 1} := by
  ext x; rw [unitSquare_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, boxDist_def,
    show vecBoxminus 0 x = -x from funext fun i ↦ by simp [vecBoxminus_apply], norm_neg]

/-- Five-segment decomposition `C_∞(0, 1] = [a, b] ∪ [b, d] ∪ [d, f] ∪ [f, h] ∪ [h, a]`
(Eq. 1522 and Fig. 6). -/
theorem unitSquare_eq_union_segments :
    unitSquare = segment ℝ sqPtA sqPtB ∪ segment ℝ sqPtB sqPtD ∪ segment ℝ sqPtD sqPtF ∪
      segment ℝ sqPtF sqPtH ∪ segment ℝ sqPtH sqPtA := by
  have hab : ∀ x, x ∈ segment ℝ sqPtA sqPtB ↔ x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 :=
    mem_segment_fin2_vert zero_lt_one
  have hbd : ∀ x, x ∈ segment ℝ sqPtB sqPtD ↔ x 1 = 1 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1 := fun x ↦ by
    rw [segment_symm]; exact mem_segment_fin2_horiz (by norm_num : (-1 : ℝ) < 1) x
  have hdf : ∀ x, x ∈ segment ℝ sqPtD sqPtF ↔ x 0 = -1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 := fun x ↦ by
    rw [segment_symm]; exact mem_segment_fin2_vert (by norm_num : (-1 : ℝ) < 1) x
  have hfh : ∀ x, x ∈ segment ℝ sqPtF sqPtH ↔ x 1 = -1 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1 :=
    mem_segment_fin2_horiz (by norm_num : (-1 : ℝ) < 1)
  have hha : ∀ x, x ∈ segment ℝ sqPtH sqPtA ↔ x 0 = 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0 :=
    mem_segment_fin2_vert (by norm_num : (-1 : ℝ) < 0)
  ext x; simp only [Set.mem_union, hab, hbd, hdf, hfh, hha]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases unitSquare_cases hx with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h0, h1, h2⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h0, h1, h2.le⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h0, h1, h2.le⟩))
    · exact Or.inl (Or.inr ⟨h0, h1.le, h2⟩)
    · exact Or.inr ⟨h0, h1.le, h2.le⟩
  · rw [mem_unitSquare_iff]
    rcases hx with (((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩
    · rw [h0, abs_one]; exact max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)
    · rw [h0, abs_one]; exact max_eq_right (abs_le.mpr ⟨h1, h2⟩)
    · rw [h0, abs_neg, abs_one]; exact max_eq_left (abs_le.mpr ⟨h1, h2⟩)
    · rw [h0, abs_neg, abs_one]; exact max_eq_right (abs_le.mpr ⟨h1, h2⟩)
    · rw [h0, abs_one]; exact max_eq_left (abs_le.mpr ⟨h1, by linarith⟩)

/-- Segment-wise branch formulas for `alphaMap` on `[a, b]`, `[b, d]`, `[d, f]`, `[f, h]`, and
`[h, a) = [h, a] \ {a}` (Eq. 1629–1631). -/
theorem alphaMap_on_segments :
    (∀ x ∈ segment ℝ sqPtA sqPtB, alphaMap x = x 1) ∧
    (∀ x ∈ segment ℝ sqPtB sqPtD, alphaMap x = 2 - x 0) ∧
    (∀ x ∈ segment ℝ sqPtD sqPtF, alphaMap x = 4 - x 1) ∧
    (∀ x ∈ segment ℝ sqPtF sqPtH, alphaMap x = 6 + x 0) ∧
    (∀ x ∈ segment ℝ sqPtH sqPtA \ {sqPtA}, alphaMap x = 8 + x 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ⟨hx, hne⟩ ↦ ?_⟩
  · obtain ⟨h0, h1, _⟩ := (mem_segment_fin2_vert zero_lt_one x).mp hx
    rw [alphaMap_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, h1⟩ h]
  · rw [segment_symm] at hx
    obtain ⟨h1, _, h0⟩ := (mem_segment_fin2_horiz (by norm_num : (-1 : ℝ) < 1) x).mp hx
    rw [alphaMap_def]; split_ifs <;> linarith
  · rw [segment_symm] at hx
    obtain ⟨h0, _, h1⟩ := (mem_segment_fin2_vert (by norm_num : (-1 : ℝ) < 1) x).mp hx
    rw [alphaMap_def]; split_ifs with c1 <;> [linarith [c1.1]; linarith; rfl]
  · obtain ⟨h1, h0, _⟩ := (mem_segment_fin2_horiz (by norm_num : (-1 : ℝ) < 1) x).mp hx
    rw [alphaMap_def]; split_ifs with c1 <;> [linarith [c1.2]; linarith; linarith; rfl]
  · obtain ⟨h0, _, h1⟩ := (mem_segment_fin2_vert (by norm_num : (-1 : ℝ) < 0) x).mp hx
    have hx1_lt : x 1 < 0 := lt_of_le_of_ne h1 fun h10 ↦ hne (by
      ext i; fin_cases i <;> simp [sqPtA, h0, h10])
    rw [alphaMap_def]; split_ifs with c1 <;>
      [linarith [c1.2]; linarith; linarith; linarith; rfl]

/-- The `8`-periodic pseudo-cosine `pcos θ = cos_∞(α⁻¹(θ mod 8), e₁)`. -/
noncomputable def pcos (θ : ℝ) : ℝ := boxCos (alphaInv (θ - 8 * ⌊θ / 8⌋)) e1Vec
theorem pcos_def (θ : ℝ) : pcos θ = boxCos (alphaInv (θ - 8 * ⌊θ / 8⌋)) e1Vec := rfl
/-- Repaired `8`-periodic pseudo-sine `psin θ = sin_∞(e₁, α⁻¹(θ mod 8))` (correcting the
argument order `sin_∞(α⁻¹(θ), e₁)` in Eq. (1697) and `8 - θ` on `[7, 8]` in Eq. (1702)). -/
noncomputable def psin (θ : ℝ) : ℝ := boxSin e1Vec (alphaInv (θ - 8 * ⌊θ / 8⌋))
theorem psin_def (θ : ℝ) : psin θ = boxSin e1Vec (alphaInv (θ - 8 * ⌊θ / 8⌋)) := rfl
/-- Literal Eq. (1702) pseudo-sine function with `8 - θ` on `[7, 8)` mod `8`, matching the source
formula for errata witnessing. -/
noncomputable def paperPsin (θ : ℝ) : ℝ :=
  let φ := θ - 8 * ⌊θ / 8⌋
  if φ ≤ 1 then φ else if φ ≤ 3 then 1 else if φ ≤ 5 then 4 - φ else if φ ≤ 7 then -1 else 8 - φ
theorem paperPsin_def (θ : ℝ) : paperPsin θ =
    let φ := θ - 8 * ⌊θ / 8⌋
    if φ ≤ 1 then φ else if φ ≤ 3 then 1
    else if φ ≤ 5 then 4 - φ else if φ ≤ 7 then -1 else 8 - φ := rfl
private lemma mod8_mem_Ico (θ : ℝ) : θ - 8 * (⌊θ / 8⌋ : ℝ) ∈ Ico (0 : ℝ) 8 :=
  ⟨by linarith [Int.floor_le (θ / 8)], by linarith [Int.lt_floor_add_one (θ / 8)]⟩
private lemma mod8_add_int (θ : ℝ) (k : ℤ) :
    (θ + 8 * (k : ℝ)) - 8 * (⌊(θ + 8 * (k : ℝ)) / 8⌋ : ℝ) = θ - 8 * (⌊θ / 8⌋ : ℝ) := by
  rw [show (θ + 8 * (k : ℝ)) / 8 = θ / 8 + (k : ℝ) by ring, Int.floor_add_intCast, Int.cast_add]
  ring
private lemma mod8_eq_self {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 8) : θ - 8 * (⌊θ / 8⌋ : ℝ) = θ := by
  have hf : ⌊θ / 8⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [hf]; simp
private lemma boxCos_e1Vec {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) : boxCos x e1Vec = x 0 := by
  have hnorm : ‖x‖ = 1 := hx
  rw [boxCos_def, hnorm, norm_e1Vec, mul_one, div_one, boxInner_def,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
    fsum_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp [e1Vec_def]
private lemma boxSin_e1Vec {x : Fin 2 → ℝ} (hx : x ∈ unitSquare) : boxSin e1Vec x = x 1 := by
  have hnorm : ‖x‖ = 1 := hx
  rw [boxSin_def, hnorm, norm_e1Vec, one_mul, div_one, boxDet_fin_two]; simp [e1Vec_def]
theorem pcos_periodic_int (θ : ℝ) (k : ℤ) : pcos (θ + 8 * (k : ℝ)) = pcos θ := by
  rw [pcos_def, pcos_def, mod8_add_int]
theorem psin_periodic_int (θ : ℝ) (k : ℤ) : psin (θ + 8 * (k : ℝ)) = psin θ := by
  rw [psin_def, psin_def, mod8_add_int]
theorem paperPsin_periodic_int (θ : ℝ) (k : ℤ) : paperPsin (θ + 8 * (k : ℝ)) = paperPsin θ := by
  rw [paperPsin_def, paperPsin_def, mod8_add_int]
theorem pcos_eq_coord {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 8) : pcos θ = (alphaInv θ) 0 := by
  rw [pcos_def, mod8_eq_self hθ]
  exact boxCos_e1Vec (alphaInv_mem_unitSquare (Ico_subset_Icc_self hθ))
theorem psin_eq_coord {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 8) : psin θ = (alphaInv θ) 1 := by
  rw [psin_def, mod8_eq_self hθ]
  exact boxSin_e1Vec (alphaInv_mem_unitSquare (Ico_subset_Icc_self hθ))
private lemma pcos_at_eight : pcos 8 = 1 := by
  rw [pcos_def, show (8 : ℝ) - 8 * (⌊(8 : ℝ) / 8⌋ : ℝ) = 0 by norm_num,
    boxCos_e1Vec (alphaInv_mem_unitSquare ⟨by norm_num, by norm_num⟩), alphaInv_def]; norm_num
private lemma psin_at_eight : psin 8 = 0 := by
  rw [psin_def, show (8 : ℝ) - 8 * (⌊(8 : ℝ) / 8⌋ : ℝ) = 0 by norm_num,
    boxSin_e1Vec (alphaInv_mem_unitSquare ⟨by norm_num, by norm_num⟩), alphaInv_def]; norm_num

/-- Piecewise formula for `pcos (θ + 8 * k)` on `[0, 8]`. -/
theorem pcos_branches (θ : ℝ) (k : ℤ) :
    (θ ∈ Icc (0 : ℝ) 1 → pcos (θ + 8 * (k : ℝ)) = 1) ∧
    (θ ∈ Icc (1 : ℝ) 3 → pcos (θ + 8 * (k : ℝ)) = 2 - θ) ∧
    (θ ∈ Icc (3 : ℝ) 5 → pcos (θ + 8 * (k : ℝ)) = -1) ∧
    (θ ∈ Icc (5 : ℝ) 7 → pcos (θ + 8 * (k : ℝ)) = -6 + θ) ∧
    (θ ∈ Icc (7 : ℝ) 8 → pcos (θ + 8 * (k : ℝ)) = 1) := by
  rw [pcos_periodic_int]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h1, h3⟩ ↦ ?_, fun ⟨h3, h5⟩ ↦ ?_, fun ⟨h5, h7⟩ ↦ ?_,
      fun ⟨h7, h8⟩ ↦ ?_⟩
  · rw [pcos_eq_coord ⟨h0, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [simp [heq]; linarith; linarith; linarith; linarith]
  · rw [pcos_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [(simp [heq]; linarith); simp [heq]; linarith; linarith; linarith]
  · rw [pcos_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [linarith; (simp [heq]; linarith); simp [heq]; linarith; linarith]
  · rw [pcos_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [linarith; linarith; (simp [heq]; linarith); (simp [heq]; ring); linarith]
  · rcases h8.eq_or_lt with rfl | hlt
    · exact pcos_at_eight
    · rw [pcos_eq_coord ⟨by linarith, hlt⟩]
      rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
          ⟨_, heq⟩ <;> [linarith; linarith; linarith; (simp [heq]; linarith); simp [heq]]

/-- Repaired piecewise formula for `psin (θ + 8 * k)` on `[0, 8]`, with `θ - 8` on `[7, 8]`. -/
theorem psin_branches (θ : ℝ) (k : ℤ) :
    (θ ∈ Icc (0 : ℝ) 1 → psin (θ + 8 * (k : ℝ)) = θ) ∧
    (θ ∈ Icc (1 : ℝ) 3 → psin (θ + 8 * (k : ℝ)) = 1) ∧
    (θ ∈ Icc (3 : ℝ) 5 → psin (θ + 8 * (k : ℝ)) = 4 - θ) ∧
    (θ ∈ Icc (5 : ℝ) 7 → psin (θ + 8 * (k : ℝ)) = -1) ∧
    (θ ∈ Icc (7 : ℝ) 8 → psin (θ + 8 * (k : ℝ)) = θ - 8) := by
  rw [psin_periodic_int]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h1, h3⟩ ↦ ?_, fun ⟨h3, h5⟩ ↦ ?_, fun ⟨h5, h7⟩ ↦ ?_,
      fun ⟨h7, h8⟩ ↦ ?_⟩
  · rw [psin_eq_coord ⟨h0, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [simp [heq]; linarith; linarith; linarith; linarith]
  · rw [psin_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [(simp [heq]; linarith); simp [heq]; linarith; linarith; linarith]
  · rw [psin_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [linarith; (simp [heq]; linarith); simp [heq]; linarith; linarith]
  · rw [psin_eq_coord ⟨by linarith, by linarith⟩]
    rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
        ⟨_, heq⟩ <;> [linarith; linarith; (simp [heq]; linarith); simp [heq]; linarith]
  · rcases h8.eq_or_lt with rfl | hlt
    · rw [psin_at_eight]; norm_num
    · rw [psin_eq_coord ⟨by linarith, hlt⟩]
      rcases alphaInv_cases θ with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ |
          ⟨_, heq⟩ <;> [linarith; linarith; linarith; (simp [heq]; linarith); simp [heq]]

/-- Piecewise verification of literal Eq. (1702) (`paperPsin`). -/
theorem paperPsin_branches (θ : ℝ) (k : ℤ) :
    (θ ∈ Icc (0 : ℝ) 1 → paperPsin (θ + 8 * (k : ℝ)) = θ) ∧
    (θ ∈ Icc (1 : ℝ) 3 → paperPsin (θ + 8 * (k : ℝ)) = 1) ∧
    (θ ∈ Icc (3 : ℝ) 5 → paperPsin (θ + 8 * (k : ℝ)) = 4 - θ) ∧
    (θ ∈ Icc (5 : ℝ) 7 → paperPsin (θ + 8 * (k : ℝ)) = -1) ∧
    (θ ∈ Ioo (7 : ℝ) 8 → paperPsin (θ + 8 * (k : ℝ)) = 8 - θ) := by
  rw [paperPsin_periodic_int, paperPsin_def]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h1, h3⟩ ↦ ?_, fun ⟨h3, h5⟩ ↦ ?_, fun ⟨h5, h7⟩ ↦ ?_,
      fun ⟨h7, h8⟩ ↦ ?_⟩
  · rw [mod8_eq_self ⟨h0, by linarith⟩]; dsimp; split_ifs <;> linarith
  · rw [mod8_eq_self ⟨by linarith, by linarith⟩]; dsimp; split_ifs <;> linarith
  · rw [mod8_eq_self ⟨by linarith, by linarith⟩]; dsimp; split_ifs <;> linarith
  · rw [mod8_eq_self ⟨by linarith, by linarith⟩]; dsimp; split_ifs <;> linarith
  · rw [mod8_eq_self ⟨by linarith, h8⟩]; dsimp; split_ifs <;> linarith

/-- Normalization identity `max |pcos θ| |psin θ| = 1` for all `θ : ℝ`. -/
theorem max_abs_pcos_abs_psin (θ : ℝ) : max |pcos θ| |psin θ| = 1 := by
  let φ := θ - 8 * (⌊θ / 8⌋ : ℝ)
  have hx := alphaInv_mem_unitSquare (Ico_subset_Icc_self (mod8_mem_Ico θ))
  have hsin_neg : boxSin e1Vec (alphaInv φ) = -boxSin (alphaInv φ) e1Vec := by
    rw [boxSin_def, boxSin_def, norm_e1Vec, mul_one, one_mul, boxDet_fin_two,
      boxDet_fin_two, boxminus_def, boxminus_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e1Vec_def,
      one_mul, zero_mul, mul_one, mul_zero, neg_zero]
    rw [← neg_div, neg_boxplus, neg_zero, neg_neg, boxplus_comm]
  change max |boxCos (alphaInv φ) e1Vec| |boxSin e1Vec (alphaInv φ)| = 1
  rw [hsin_neg, abs_neg]
  exact max_abs_boxCos_abs_boxSin (ne_zero_of_mem_unitSquare hx) e1Vec_ne_zero
theorem abs_pcos_le_one (θ : ℝ) : |pcos θ| ≤ 1 :=
  (le_max_left _ _).trans_eq (max_abs_pcos_abs_psin θ)
theorem abs_psin_le_one (θ : ℝ) : |psin θ| ≤ 1 :=
  (le_max_right _ _).trans_eq (max_abs_pcos_abs_psin θ)
end TrigAndSquare

/-! ### Complex Scalar Field Formalism -/
section ComplexField

/-- The `φ_p`-unit sphere `C_{φ_p}(0, 1] = {x : Fin n → ℝ | ‖x‖_{φ_p} = 1}`. -/
def phiCircle (p n : ℕ) : Set (Fin n → ℝ) := {x | phiNorm p x = 1}
theorem phiCircle_def (p n : ℕ) : phiCircle p n = {x : Fin n → ℝ | phiNorm p x = 1} := rfl
theorem vecPhi_image_phiCircle (p n : ℕ) :
    (fun x ↦ WithLp.toLp 2 (vecPhi p n x)) '' phiCircle p n =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext y; rw [Set.mem_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hxy]
    have hx' : realOddRoot p ‖WithLp.toLp 2 (vecPhi p n x)‖ = 1 := by
      simpa [phiCircle_def, phiNorm_def] using hx
    exact (realOddRoot_eq_iff p).mp (hx'.trans (realOddRoot_one p).symm)
  · refine ⟨(vecPhi p n).symm y.ofLp, ?_, ?_⟩
    · rw [phiCircle_def, Set.mem_ofPred_eq, phiNorm_def, (vecPhi p n).apply_symm_apply]
      simpa using hy.symm ▸ realOddRoot_one p
    · ext i; simp
/-- The `φ_p`-unit circle in `ℂ`: `C^♮_{φ_p}(0, 1] = {z | ‖(z.re, z.im)‖_{φ_p} = 1}`. -/
def cPhiCircle (p : ℕ) : Set ℂ := {z | phiNorm p ![z.re, z.im] = 1}
theorem cPhiCircle_def (p : ℕ) : cPhiCircle p = {z : ℂ | phiNorm p ![z.re, z.im] = 1} := rfl
@[simp, grind =] theorem mem_cPhiCircle_iff (p : ℕ) {z : ℂ} :
    z ∈ cPhiCircle p ↔ phiNorm p ![z.re, z.im] = 1 := Iff.rfl
/-- The Chebyshev unit square circle in `ℂ`: `C^♮_∞(0, 1] = {z | max |z.re| |z.im| = 1}`. -/
def cBoxCircle : Set ℂ := {z | max |z.re| |z.im| = 1}
theorem cBoxCircle_def : cBoxCircle = {z : ℂ | max |z.re| |z.im| = 1} := rfl
@[simp, grind =] theorem mem_cBoxCircle_iff {z : ℂ} :
    z ∈ cBoxCircle ↔ max |z.re| |z.im| = 1 := Iff.rfl
/-- The complex componentwise odd-power bijection `φ_p^♮(a + ib) = φ_p(a) + i φ_p(b)`. -/
def phiNatural (p : ℕ) (z : ℂ) : ℂ := ⟨realOddPow p z.re, realOddPow p z.im⟩
theorem phiNatural_def (p : ℕ) (z : ℂ) :
    phiNatural p z = ⟨realOddPow p z.re, realOddPow p z.im⟩ := rfl
@[simp, grind =] theorem phiNatural_re (p : ℕ) (z : ℂ) :
    (phiNatural p z).re = realOddPow p z.re := rfl
@[simp, grind =] theorem phiNatural_im (p : ℕ) (z : ℂ) :
    (phiNatural p z).im = realOddPow p z.im := rfl
/-- The inverse map `(φ_p^♮)⁻¹(a + ib) = φ_p⁻¹(a) + i φ_p⁻¹(b)` on `ℂ`. -/
noncomputable def phiNaturalInv (p : ℕ) (z : ℂ) : ℂ := ⟨realOddRoot p z.re, realOddRoot p z.im⟩
theorem phiNaturalInv_def (p : ℕ) (z : ℂ) :
    phiNaturalInv p z = ⟨realOddRoot p z.re, realOddRoot p z.im⟩ := rfl
@[simp, grind =] theorem phiNaturalInv_re (p : ℕ) (z : ℂ) :
    (phiNaturalInv p z).re = realOddRoot p z.re := rfl
@[simp, grind =] theorem phiNaturalInv_im (p : ℕ) (z : ℂ) :
    (phiNaturalInv p z).im = realOddRoot p z.im := rfl
@[simp, grind =] theorem phiNaturalInv_phiNatural (p : ℕ) (z : ℂ) :
    phiNaturalInv p (phiNatural p z) = z := by apply Complex.ext <;> simp
@[simp, grind =] theorem phiNatural_phiNaturalInv (p : ℕ) (z : ℂ) :
    phiNatural p (phiNaturalInv p z) = z := by apply Complex.ext <;> simp
theorem phiNatural_injective (p : ℕ) : Function.Injective (phiNatural p) :=
  Function.LeftInverse.injective (phiNaturalInv_phiNatural p)
theorem phiNatural_bijective (p : ℕ) : Function.Bijective (phiNatural p) :=
  ⟨phiNatural_injective p, fun w ↦ ⟨phiNaturalInv p w, phiNatural_phiNaturalInv p w⟩⟩
/-- True `(2p+1)`-homogeneity of `φ_p^♮` under real scalar multiplication. -/
theorem phiNatural_real_smul (p : ℕ) (ρ : ℝ) (z : ℂ) :
    phiNatural p ((ρ : ℂ) * z) = ((realOddPow p ρ : ℝ) : ℂ) * phiNatural p z := by
  apply Complex.ext <;> simp [realOddPow_mul]
theorem phiNaturalInv_real_smul (p : ℕ) (ρ : ℝ) (z : ℂ) :
    phiNaturalInv p ((ρ : ℂ) * z) = ((realOddRoot p ρ : ℝ) : ℂ) * phiNaturalInv p z := by
  apply Complex.ext <;> simp [realOddRoot_mul]
/-- True polar decomposition of `(φ_p^♮)⁻¹(ρ e^{iθ})`. -/
theorem phiNaturalInv_polar (p : ℕ) (ρ θ : ℝ) :
    phiNaturalInv p ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((realOddRoot p ρ : ℝ) : ℂ) *
        ⟨realOddRoot p (Real.cos θ), realOddRoot p (Real.sin θ)⟩ := by
  rw [phiNaturalInv_real_smul]; congr 1
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
/-- Transported complex multiplication `z ·_p w = (φ_p^♮)⁻¹(φ_p^♮(z) φ_p^♮(w))`. -/
noncomputable def cPhiMul (p : ℕ) (z w : ℂ) : ℂ :=
  phiNaturalInv p (phiNatural p z * phiNatural p w)
theorem cPhiMul_def (p : ℕ) (z w : ℂ) :
    cPhiMul p z w = phiNaturalInv p (phiNatural p z * phiNatural p w) := rfl

/-- Explicit coordinate formula `z ·_p w = (ac ⊖_p bd) + i(ad ⊕_p bc)`. -/
theorem cPhiMul_eq (p : ℕ) (z w : ℂ) :
    cPhiMul p z w = ⟨phiSub p (z.re * w.re) (z.im * w.im),
      phiAdd p (z.re * w.im) (z.im * w.re)⟩ := by
  apply Complex.ext <;> simp [cPhiMul_def, phiSub_eq, phiAdd_def, realOddPow_mul]

/-- Limit complex multiplication `z ⊠ w = (ac ⊟ bd) + i(ad ⊞ bc)`. -/
noncomputable def cBoxMul (z w : ℂ) : ℂ :=
  ⟨boxminus (z.re * w.re) (z.im * w.im), boxplus (z.re * w.im) (z.im * w.re)⟩
theorem cBoxMul_def (z w : ℂ) :
    cBoxMul z w = ⟨boxminus (z.re * w.re) (z.im * w.im),
      boxplus (z.re * w.im) (z.im * w.re)⟩ := rfl
@[simp, grind =] theorem cBoxMul_re (z w : ℂ) :
    (cBoxMul z w).re = boxminus (z.re * w.re) (z.im * w.im) := rfl
@[simp, grind =] theorem cBoxMul_im (z w : ℂ) :
    (cBoxMul z w).im = boxplus (z.re * w.im) (z.im * w.re) := rfl

/-- Convergence `z ·_p w → z ⊠ w` in `ℂ` as `p → ∞`. -/
theorem tendsto_cPhiMul_cBoxMul (z w : ℂ) :
    Tendsto (fun p ↦ cPhiMul p z w) atTop (𝓝 (cBoxMul z w)) := by
  have hre : Tendsto (fun p ↦ (cPhiMul p z w).re) atTop (𝓝 (cBoxMul z w).re) := by
    simpa only [cPhiMul_eq, cBoxMul_re] using tendsto_phiSub_boxminus (z.re * w.re) (z.im * w.im)
  have him : Tendsto (fun p ↦ (cPhiMul p z w).im) atTop (𝓝 (cBoxMul z w).im) := by
    simpa only [cPhiMul_eq, cBoxMul_im] using tendsto_phiAdd_boxplus (z.re * w.im) (z.im * w.re)
  have hlim := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul
      (tendsto_const_nhds (x := Complex.I)))
  simpa only [Function.comp_apply, Complex.re_add_im] using hlim

theorem cBoxMul_comm (z w : ℂ) : cBoxMul z w = cBoxMul w z := by
  apply Complex.ext <;> simp [mul_comm, boxplus_comm]
@[simp, grind =] theorem cBoxMul_zero (z : ℂ) : cBoxMul z 0 = 0 := by apply Complex.ext <;> simp
@[simp, grind =] theorem zero_cBoxMul (z : ℂ) : cBoxMul 0 z = 0 := by apply Complex.ext <;> simp
@[simp, grind =] theorem cBoxMul_one (z : ℂ) : cBoxMul z 1 = z := by apply Complex.ext <;> simp
@[simp, grind =] theorem one_cBoxMul (z : ℂ) : cBoxMul 1 z = z := by apply Complex.ext <;> simp

theorem cBoxMul_smul_left (α : ℝ) (z w : ℂ) : cBoxMul (α • z) w = α • cBoxMul z w := by
  apply Complex.ext <;> simp [Complex.real_smul, mul_assoc, boxminus_def, mul_boxplus]
theorem cBoxMul_smul_right (α : ℝ) (z w : ℂ) : cBoxMul z (α • w) = α • cBoxMul z w := by
  rw [cBoxMul_comm, cBoxMul_smul_left, cBoxMul_comm]

/-- `2 × 2` real matrix representation of `z = a + ib`. -/
def complexRepMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, -z.im; z.im, z.re]
theorem complexRepMat_def (z : ℂ) : complexRepMat z = !![z.re, -z.im; z.im, z.re] := rfl

/-- Limit matrix product `(A ⊠ B)_{ij} = ϝ_k (A_{ik} B_{kj})`. -/
noncomputable def boxMatMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ fsum Finset.univ (fun k ↦ A i k * B k j)
theorem boxMatMul_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    boxMatMul A B = Matrix.of fun i j ↦ fsum Finset.univ (fun k ↦ A i k * B k j) := rfl

/-- Compatibility of `cBoxMul` with the limit matrix product on `complexRepMat`. -/
theorem boxMatMul_complexRepMat (z w : ℂ) :
    boxMatMul (complexRepMat z) (complexRepMat w) = complexRepMat (cBoxMul z w) := by
  ext i j
  rw [boxMatMul_def, Matrix.of_apply,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext k; fin_cases k <;> simp,
    fsum_pair (by decide : (0 : Fin 2) ≠ 1)]
  fin_cases i <;> fin_cases j <;>
    simp [complexRepMat_def, cBoxMul_def, boxminus_def, neg_boxplus, boxplus_comm]

/-- The `φ_p`-modulus `|z|_p = ‖(z.re, z.im)‖_{φ_p}` on `ℂ`. -/
noncomputable def cPhiNorm (p : ℕ) (z : ℂ) : ℝ := phiNorm p ![z.re, z.im]
theorem cPhiNorm_def (p : ℕ) (z : ℂ) : cPhiNorm p z = phiNorm p ![z.re, z.im] := rfl

/-- The Chebyshev modulus `|z|_∞ = max |z.re| |z.im|` on `ℂ`. -/
def cBoxNorm (z : ℂ) : ℝ := max |z.re| |z.im|
theorem cBoxNorm_def (z : ℂ) : cBoxNorm z = max |z.re| |z.im| := rfl
theorem cBoxNorm_eq_norm_vec (z : ℂ) : cBoxNorm z = ‖![z.re, z.im]‖ := by
  rw [cBoxNorm_def, norm_fin2_eq_max]; rfl
theorem tendsto_cPhiNorm_cBoxNorm (z : ℂ) :
    Tendsto (fun p ↦ cPhiNorm p z) atTop (𝓝 (cBoxNorm z)) := by
  simpa only [cPhiNorm_def, cBoxNorm_eq_norm_vec] using tendsto_phiNorm_norm ![z.re, z.im]
theorem cBoxNorm_nonneg (z : ℂ) : 0 ≤ cBoxNorm z := by rw [cBoxNorm_def]; positivity
@[simp, grind =] theorem cBoxNorm_zero : cBoxNorm 0 = 0 := by simp [cBoxNorm_def]
@[simp, grind =] theorem cBoxNorm_eq_zero_iff {z : ℂ} : cBoxNorm z = 0 ↔ z = 0 := by
  rw [cBoxNorm_def]
  refine ⟨fun h ↦ Complex.ext (abs_eq_zero.mp (le_antisymm (le_max_left _ _ |>.trans_eq h)
      (abs_nonneg _))) (abs_eq_zero.mp (le_antisymm (le_max_right _ _ |>.trans_eq h)
      (abs_nonneg _))), fun h ↦ by subst h; simp⟩
theorem cBoxNorm_smul (α : ℝ) (z : ℂ) : cBoxNorm (α • z) = |α| * cBoxNorm z := by
  simp [cBoxNorm_def, Complex.real_smul, abs_mul, mul_max_of_nonneg]
@[simp, grind =] theorem cBoxNorm_conj (z : ℂ) :
    cBoxNorm ((starRingEnd ℂ) z) = cBoxNorm z := by
  simp [cBoxNorm_def]
theorem cBoxNorm_star (z : ℂ) : cBoxNorm (star z) = cBoxNorm z := by
  simp [cBoxNorm_def]
theorem mem_cBoxCircle_iff_cBoxNorm {z : ℂ} : z ∈ cBoxCircle ↔ cBoxNorm z = 1 := Iff.rfl

/-- Extension of `boxplus` to `ℂ`: `z ⊞ w = (z.re ⊞ w.re) + i(z.im ⊞ w.im)`. -/
noncomputable def cBoxplus (z w : ℂ) : ℂ := ⟨boxplus z.re w.re, boxplus z.im w.im⟩
theorem cBoxplus_def (z w : ℂ) : cBoxplus z w = ⟨boxplus z.re w.re, boxplus z.im w.im⟩ := rfl
theorem cBoxplus_comm (z w : ℂ) : cBoxplus z w = cBoxplus w z := by
  apply Complex.ext <;> exact boxplus_comm _ _
@[simp, grind =] theorem cBoxplus_self (z : ℂ) : cBoxplus z z = z := by
  apply Complex.ext <;> simp [cBoxplus_def]

/-- Polar representation on `ℂ` with `pcos` and repaired `psin` (part `(a)`): for all `z : ℂ`,
there exists `θ ∈ [0, 8)` with `z = |z|_∞ (pcos θ + i psin θ)`. -/
theorem exists_theta_Ico_eq_cBoxNorm_mul_pcos_psin (z : ℂ) :
    ∃ θ ∈ Ico (0 : ℝ) 8, z = (cBoxNorm z : ℂ) * ⟨pcos θ, psin θ⟩ := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  have hr : 0 < cBoxNorm z := lt_of_le_of_ne (cBoxNorm_nonneg z)
    (Ne.symm (cBoxNorm_eq_zero_iff.not.mpr hz))
  let u : Fin 2 → ℝ := ![z.re / cBoxNorm z, z.im / cBoxNorm z]
  have hu : u ∈ unitSquare := by
    rw [mem_unitSquare_iff]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, abs_div, abs_of_pos hr]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hr.le),
      ← cBoxNorm_def, mul_inv_cancel₀ hr.ne']
  refine ⟨alphaMap u, alphaMap_mem_Ico hu, ?_⟩
  have hθ := alphaMap_mem_Ico hu
  have hcos : pcos (alphaMap u) = u 0 := by rw [pcos_eq_coord hθ, alphaInv_alphaMap hu]
  have hsin : psin (alphaMap u) = u 1 := by rw [psin_eq_coord hθ, alphaInv_alphaMap hu]
  apply Complex.ext <;> simp [hcos, hsin, u, mul_div_cancel₀ _ hr.ne']

/-- Polar representation on `ℂ` (part `(a)`): `∃ θ ∈ [0, 8], z = |z|_∞ (pcos θ + i psin θ)`. -/
theorem exists_theta_eq_cBoxNorm_mul_pcos_psin (z : ℂ) :
    ∃ θ ∈ Icc (0 : ℝ) 8, z = (cBoxNorm z : ℂ) * ⟨pcos θ, psin θ⟩ :=
  let ⟨θ, hθ, hz⟩ := exists_theta_Ico_eq_cBoxNorm_mul_pcos_psin z
  ⟨θ, Ico_subset_Icc_self hθ, hz⟩

/-- Part `(b)`: `z ⊠ star z = |z|_∞^2` and `√(z ⊠ star z).re = |z|_∞`. -/
theorem cBoxMul_star_self (z : ℂ) : cBoxMul z (star z) = ((cBoxNorm z ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [cBoxMul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      mul_neg, boxminus_def, neg_neg, ← sq, boxplus_of_nonneg (sq_nonneg _) (sq_nonneg _),
      cBoxNorm_def]
    rcases le_total |z.re| |z.im| with hle | hle
    · have hsq : z.re ^ 2 ≤ z.im ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [max_eq_right hle, max_eq_right hsq, sq_abs]
    · have hsq : z.im ^ 2 ≤ z.re ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [max_eq_left hle, max_eq_left hsq, sq_abs]
  · simp only [cBoxMul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im,
      mul_comm, mul_neg, boxplus_comm, boxplus_neg_self]

theorem sqrt_re_cBoxMul_star_self (z : ℂ) : Real.sqrt (cBoxMul z (star z)).re = cBoxNorm z := by
  rw [cBoxMul_star_self, Complex.ofReal_re, Real.sqrt_sq (cBoxNorm_nonneg z)]

/-- Repaired part `(c)`: multiplicative inverse in `(ℂ, ⊠)` for `z ≠ 0`. -/
theorem cBoxMul_inv_cancel {z : ℂ} (hz : z ≠ 0) :
    cBoxMul z (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) = 1 := by
  have hn : cBoxNorm z ^ 2 ≠ 0 := pow_ne_zero 2 (cBoxNorm_eq_zero_iff.not.mpr hz)
  rw [cBoxMul_smul_right, cBoxMul_star_self, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, inv_mul_cancel₀ (by exact_mod_cast hn)]

private lemma abs_boxplus_lt_one_eq_opp {u v : ℝ} (hmax : max |u| |v| = 1)
    (hlt : |boxplus u v| < 1) : |u| = 1 ∧ |v| = 1 ∧ u = -v := by
  rcases lt_trichotomy |u| |v| with h | h | h
  · rw [boxplus_of_abs_lt h] at hlt; rw [max_eq_right h.le] at hmax; linarith
  · have hu1 : |u| = 1 := by rwa [← h, max_self] at hmax
    have hv1 : |v| = 1 := h.symm.trans hu1
    rcases abs_eq_abs.mp h with rfl | huv
    · rw [boxplus_self, hu1] at hlt; linarith
    · exact ⟨hu1, hv1, huv⟩
  · rw [boxplus_of_abs_gt h] at hlt; rw [max_eq_left h.le] at hmax; linarith

private lemma abs_eq_one_of_mul_eq_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : |x| * |y| = 1) : |x| = 1 ∧ |y| = 1 :=
  ⟨le_antisymm hx (by nlinarith [abs_nonneg x, abs_nonneg y]),
   le_antisymm hy (by nlinarith [abs_nonneg x, abs_nonneg y])⟩

/-- Part `(d)`: the Chebyshev unit square `cBoxCircle` is closed under `cBoxMul`. -/
theorem cBoxMul_mem_cBoxCircle {z w : ℂ} (hz : z ∈ cBoxCircle) (hw : w ∈ cBoxCircle) :
    cBoxMul z w ∈ cBoxCircle := by
  rw [mem_cBoxCircle_iff] at hz hw ⊢
  set a := z.re; set b := z.im; set c := w.re; set d := w.im
  have ha1 : |a| ≤ 1 := (le_max_left _ _).trans_eq hz
  have hb1 : |b| ≤ 1 := (le_max_right _ _).trans_eq hz
  have hc1 : |c| ≤ 1 := (le_max_left _ _).trans_eq hw
  have hd1 : |d| ≤ 1 := (le_max_right _ _).trans_eq hw
  have hprod_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hx (abs_nonneg y)).trans (by simpa using hy)
  have hre_le : |boxminus (a * c) (b * d)| ≤ 1 := (abs_boxminus_le _ _).trans
    (max_le (hprod_le ha1 hc1) (hprod_le hb1 hd1))
  have him_le : |boxplus (a * d) (b * c)| ≤ 1 := (abs_boxplus_le _ _).trans
    ((boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans_le
      (max_le (hprod_le ha1 hd1) (hprod_le hb1 hc1)))
  refine le_antisymm (max_le hre_le him_le) ?_
  by_contra hlt; push Not at hlt
  have hlt1 : |boxminus (a * c) (b * d)| < 1 := (max_lt_iff.mp hlt).1
  have hlt2 : |boxplus (a * d) (b * c)| < 1 := (max_lt_iff.mp hlt).2
  have hfrom_re (hmax : max |a * c| |b * d| = 1) :
      a * c = b * d ∧ a * d = -(b * c) ∧ |b| = 1 ∧ |c| = 1 ∧ |d| = 1 := by
    obtain ⟨h1, h2, heq⟩ := abs_boxplus_lt_one_eq_opp (by simpa [abs_neg] using hmax) hlt1
    rw [abs_mul] at h1; rw [abs_neg, abs_mul] at h2
    obtain ⟨ha, hc⟩ := abs_eq_one_of_mul_eq_one ha1 hc1 h1
    obtain ⟨hb, hd⟩ := abs_eq_one_of_mul_eq_one hb1 hd1 h2
    obtain ⟨_, _, h2eq⟩ := abs_boxplus_lt_one_eq_opp
      (by rw [abs_mul, abs_mul, ha, hb, hc, hd, mul_one, max_self]) hlt2
    exact ⟨by linarith, h2eq, hb, hc, hd⟩
  have hfrom_im (hmax : max |a * d| |b * c| = 1) :
      a * c = b * d ∧ a * d = -(b * c) ∧ |b| = 1 ∧ |c| = 1 ∧ |d| = 1 := by
    obtain ⟨h1, h2, h2eq⟩ := abs_boxplus_lt_one_eq_opp hmax hlt2
    rw [abs_mul] at h1 h2
    obtain ⟨ha, hd⟩ := abs_eq_one_of_mul_eq_one ha1 hd1 h1
    obtain ⟨hb, hc⟩ := abs_eq_one_of_mul_eq_one hb1 hc1 h2
    obtain ⟨_, _, h1eq⟩ := abs_boxplus_lt_one_eq_opp
      (by rw [abs_neg, abs_mul, abs_mul, ha, hb, hc, hd, mul_one, max_self]) hlt1
    exact ⟨by linarith, h2eq, hb, hc, hd⟩
  have h4eq : a * c = b * d ∧ a * d = -(b * c) ∧ |b| = 1 ∧ |c| = 1 ∧ |d| = 1 := by
    rcases max_choice |a| |b| with hab | hab <;> rcases max_choice |c| |d| with hcd | hcd
    · refine hfrom_re (le_antisymm (max_le (hprod_le ha1 hc1) (hprod_le hb1 hd1)) ?_)
      calc (1 : ℝ) = |a| * |c| := by rw [hab.symm.trans hz, hcd.symm.trans hw, mul_one]
        _ = |a * c| := (abs_mul a c).symm
        _ ≤ max |a * c| |b * d| := le_max_left _ _
    · refine hfrom_im (le_antisymm (max_le (hprod_le ha1 hd1) (hprod_le hb1 hc1)) ?_)
      calc (1 : ℝ) = |a| * |d| := by rw [hab.symm.trans hz, hcd.symm.trans hw, mul_one]
        _ = |a * d| := (abs_mul a d).symm
        _ ≤ max |a * d| |b * c| := le_max_left _ _
    · refine hfrom_im (le_antisymm (max_le (hprod_le ha1 hd1) (hprod_le hb1 hc1)) ?_)
      calc (1 : ℝ) = |b| * |c| := by rw [hab.symm.trans hz, hcd.symm.trans hw, mul_one]
        _ = |b * c| := (abs_mul b c).symm
        _ ≤ max |a * d| |b * c| := le_max_right _ _
    · refine hfrom_re (le_antisymm (max_le (hprod_le ha1 hc1) (hprod_le hb1 hd1)) ?_)
      calc (1 : ℝ) = |b| * |d| := by rw [hab.symm.trans hz, hcd.symm.trans hw, mul_one]
        _ = |b * d| := (abs_mul b d).symm
        _ ≤ max |a * c| |b * d| := le_max_right _ _
  obtain ⟨h1, h2, hb, hc, hd⟩ := h4eq
  have hzero : b * (c ^ 2 + d ^ 2) = 0 := by linear_combination c * h2 - d * h1
  rw [show c ^ 2 = 1 by rw [← sq_abs, hc, one_pow],
    show d ^ 2 = 1 by rw [← sq_abs, hd, one_pow]] at hzero
  have hb0 : b = 0 := (mul_eq_zero.mp hzero).resolve_right (by norm_num)
  rw [hb0, abs_zero] at hb; norm_num at hb

/-- Part `(e)`: multiplicativity `|z ⊠ w|_∞ = |z|_∞ |w|_∞` on `ℂ`. -/
theorem cBoxNorm_cBoxMul (z w : ℂ) : cBoxNorm (cBoxMul z w) = cBoxNorm z * cBoxNorm w := by
  by_cases hz : z = 0; · subst hz; simp
  by_cases hw : w = 0; · subst hw; simp
  have hnz : 0 < cBoxNorm z := lt_of_le_of_ne (cBoxNorm_nonneg z)
    (Ne.symm (cBoxNorm_eq_zero_iff.not.mpr hz))
  have hnw : 0 < cBoxNorm w := lt_of_le_of_ne (cBoxNorm_nonneg w)
    (Ne.symm (cBoxNorm_eq_zero_iff.not.mpr hw))
  let z' : ℂ := (cBoxNorm z)⁻¹ • z
  let w' : ℂ := (cBoxNorm w)⁻¹ • w
  have hz' : z' ∈ cBoxCircle := by
    rw [mem_cBoxCircle_iff_cBoxNorm, cBoxNorm_smul, abs_inv, abs_of_pos hnz,
      inv_mul_cancel₀ hnz.ne']
  have hw' : w' ∈ cBoxCircle := by
    rw [mem_cBoxCircle_iff_cBoxNorm, cBoxNorm_smul, abs_inv, abs_of_pos hnw,
      inv_mul_cancel₀ hnw.ne']
  have hprod : cBoxMul z' w' = (cBoxNorm z * cBoxNorm w)⁻¹ • cBoxMul z w := by
    dsimp only [z', w']
    rw [cBoxMul_smul_left, cBoxMul_smul_right, smul_smul, mul_inv]
  have h1 := mem_cBoxCircle_iff_cBoxNorm.mp (cBoxMul_mem_cBoxCircle hz' hw')
  rw [hprod, cBoxNorm_smul, abs_inv, abs_of_pos (mul_pos hnz hnw), inv_mul_eq_one₀ (mul_ne_zero
    hnz.ne' hnw.ne')] at h1
  exact h1.symm

/-- Collected properties `(a)`–`(e)` for the Chebyshev complex operations. -/
theorem lemma_cBox_props (z w : ℂ) :
    (∃ θ ∈ Icc (0 : ℝ) 8, z = (cBoxNorm z : ℂ) * ⟨pcos θ, psin θ⟩) ∧
    (cBoxMul z (star z) = ((cBoxNorm z ^ 2 : ℝ) : ℂ) ∧
      Real.sqrt (cBoxMul z (star z)).re = cBoxNorm z) ∧
    (z ≠ 0 → cBoxMul z (((cBoxNorm z ^ 2)⁻¹ : ℝ) • star z) = 1) ∧
    (z ∈ cBoxCircle → w ∈ cBoxCircle → cBoxMul z w ∈ cBoxCircle) ∧
    cBoxNorm (cBoxMul z w) = cBoxNorm z * cBoxNorm w :=
  ⟨exists_theta_eq_cBoxNorm_mul_pcos_psin z, ⟨cBoxMul_star_self z, sqrt_re_cBoxMul_star_self z⟩,
    fun hz ↦ cBoxMul_inv_cancel hz, fun hz hw ↦ cBoxMul_mem_cBoxCircle hz hw, cBoxNorm_cBoxMul z w⟩

end ComplexField

end Papers.arxiv_2401_07317
