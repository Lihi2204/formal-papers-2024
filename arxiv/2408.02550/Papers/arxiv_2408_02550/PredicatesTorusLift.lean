module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCoupling
public import Papers.arxiv_2408_02550.PredicatesTorus
public import Papers.arxiv_2408_02550.PredicatesTorusFibers

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness Completeness for $\mathrm{Ttori}'$ (`Section 4.6–4.7`)

Constructive satisfiability ("if" direction) of the tiled torus predicate
$\mathrm{Ttori}'_{\mathcal{D}}$ from Section 4.6 of Michał Makowski's
paper *On the Complexity of the Conditional Independence Implication Problem With Bounded
Cardinalities* (`arXiv:2408.02550v1`), together with the positive conditional entropy witness
enforcing a designated tile (`Section 4.7`).

## Main declarations

- `predTtori'_sat_at`: given a `K × L` periodic tiling (`2 ≤ K`, `2 ≤ L`), constructs a finite
  model satisfying `predTtori'Body`, `predUnifEq F B`, exact cardinality equalities, and
  `0 < condEntropyBits p F (V_S, Vb_{Sbar}, W)` at `grid 0 0`.
- `predTtori'_sat`: "if" direction of Lemma (`Section 4.6`, line 1072): existence of a `K × L`
  periodic tiling (`2 ≤ K ≤ m`, `2 ≤ L ≤ n`) implies `predTtori' D m n`.
- `predTtori'_iff`: full semantic equivalence for `predTtori' D m n` (combining with
  `predTtori'_only_if` from `PredicatesTorus`).

## Source correspondence

- `ci-conexptime.tex`, Section 4.6 (`\label{section:tiles}`,
  lines 1071–1087) and Section 4.7 (`Enforcing the usage of a designated tile`, lines 1105–1124).

## Formalization Notes

- Uses the repaired vertical-seam set `inD21` / `inD21Quad`
  (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section TorusLift

private lemma fin_two_cases_tlift (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma predSatBase_of_comp_E {Ω β αE αE₀ αV αVb αF : Type*} [Fintype Ω] [Fintype β]
    [Fintype αE] [Fintype αE₀] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} {kU : ℕ} {rk : UnifRatParams kU} {rk1 : UnifRatParams (kU + 1)}
    {S Sbar : Finset (Fin k)} {E : Ω → αE} {E₀ : Ω → αE₀} {V : Ω → Fin k → αV}
    {Vb : Ω → Fin k → αVb} {F : Ω → αF} {φ : αE → αE₀} (hφ : Function.Injective φ)
    (hE : E₀ = φ ∘ E) (h : predSatBase p B kU rk rk1 S Sbar E₀ V Vb F) :
    predSatBase p B kU rk rk1 S Sbar E V Vb F := by
  rw [predSatBase_def] at h ⊢
  rcases h with ⟨U, hcU, hUK, hMI, hCE⟩
  have h1 : (fun ω ↦ (E₀ ω, maskRV V S ω, maskRV Vb Sbar ω)) =
      (fun t : αE × (Fin k → Option αV) × (Fin k → Option αVb) ↦ (φ t.1, t.2)) ∘
        (fun ω ↦ (E ω, maskRV V S ω, maskRV Vb Sbar ω)) := by
    ext ω : 1; simp [hE]
  have hi1 : Function.Injective
      (fun t : αE × (Fin k → Option αV) × (Fin k → Option αVb) ↦ (φ t.1, t.2)) :=
    hφ.prodMap Function.injective_id
  have h2 : (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E₀ ω, U ω)) =
      (fun t : (Fin k → Option αV) × (Fin k → Option αVb) × αE × Fin (Fintype.card Ω) ↦
        (t.1, t.2.1, φ t.2.2.1, t.2.2.2)) ∘
        (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω, U ω)) := by
    ext ω : 1; simp [hE]
  have hi2 : Function.Injective
      (fun t : (Fin k → Option αV) × (Fin k → Option αVb) × αE × Fin (Fintype.card Ω) ↦
        (t.1, t.2.1, φ t.2.2.1, t.2.2.2)) :=
    Function.injective_id.prodMap (Function.injective_id.prodMap (hφ.prodMap Function.injective_id))
  rw [h1, mutualInfoBits_def, condMutualInfoBits_comp_inj_right p U _ _ hi1,
    ← mutualInfoBits_def] at hMI
  rw [h2, condEntropyBits_comp_inj_right p F _ hi2] at hCE
  exact ⟨U, hcU, hUK, hMI, hCE⟩

private lemma prodPMF_assoc_12_3 {α β γ : Type*} (pA : PMF α) (pB : PMF β) (pC : PMF γ) :
    (prodPMF (prodPMF pA pB) pC).map (fun z ↦ (z.1.1, (z.1.2, z.2))) =
      prodPMF pA (prodPMF pB pC) := by
  ext ⟨a, b, c⟩
  rw [PMF.map_apply, tsum_eq_single ((a, b), c)]
  · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply, prodPMF_apply, mul_assoc]
  · intro ⟨⟨a', b'⟩, c'⟩ hne
    have hneq : (a, b, c) ≠ (a', b', c') := fun h ↦ hne <| by
      obtain ⟨rfl, hbc⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      rfl
    simp [hneq]

private lemma prodPMF_assoc_13_2 {α β γ : Type*} (pA : PMF α) (pB : PMF β) (pC : PMF γ) :
    (prodPMF (prodPMF pA pC) pB).map (fun z ↦ (z.1.1, (z.2, z.1.2))) =
      prodPMF pA (prodPMF pB pC) := by
  ext ⟨a, b, c⟩
  rw [PMF.map_apply, tsum_eq_single ((a, c), b)]
  · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply, prodPMF_apply]
    ring
  · intro ⟨⟨a', c'⟩, b'⟩ hne
    have hneq : (a, b, c) ≠ (a', b', c') := fun h ↦ hne <| by
      obtain ⟨rfl, hbc⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      rfl
    simp [hneq]

private lemma mutualInfoBits_symm_zero {Ω α β : Type*} [Fintype α] [Fintype β]
    {p : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : mutualInfoBits p X Y = 0) :
    mutualInfoBits p Y X = 0 := by
  rw [mutualInfoBits_def, condMutualInfoBits_comm, ← mutualInfoBits_def]
  exact h

private lemma condEntropyBits_prod_swap_zero {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (A : Ω → α) (B : Ω → β) :
    condEntropyBits p (fun ω ↦ (A ω, B ω)) (fun ω ↦ (B ω, A ω)) = 0 :=
  (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.swap, fun _ _ ↦ rfl⟩

private lemma condMutualInfoBits_cold_of_det {Ω γ αW αV αVb αF : Type*} [Fintype γ]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {p : PMF Ω}
    {T : Ω → γ} {W : Ω → αW} {V : Ω → αV} {Vb : Ω → αVb} {F : Ω → αF}
    (hWT : condEntropyBits p W T = 0) (hFT : mutualInfoBits p F T = 0)
    (hDet : condEntropyBits p (fun ω ↦ (V ω, Vb ω, F ω)) (fun ω ↦ (W ω, F ω)) = 0) :
    condMutualInfoBits p (fun ω ↦ (V ω, Vb ω, F ω)) T W = 0 := by
  have hTW_T : condEntropyBits p (fun ω ↦ (T ω, W ω)) T = 0 := by
    obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W T).1 hWT
    exact (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun t ↦ (t, g t), fun ω hω ↦ Prod.ext rfl (hg ω hω)⟩
  have hT_TW : condEntropyBits p T (fun ω ↦ (T ω, W ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.fst, fun _ _ ↦ rfl⟩
  have hTW_F : mutualInfoBits p (fun ω ↦ (T ω, W ω)) F = 0 := by
    rw [mutualInfoBits_def, condMutualInfoBits_congr_func_left hTW_T hT_TW, ← mutualInfoBits_def]
    exact mutualInfoBits_symm_zero hFT
  have hFTW : condMutualInfoBits p F T W = 0 := by
    have hchain := condMutualInfoBits_chain_rule p T W F (fun _ ↦ ())
    rw [← mutualInfoBits_def, hTW_F] at hchain
    have hcongr : condMutualInfoBits p T F (fun ω ↦ (W ω, ())) = condMutualInfoBits p T F W :=
      condMutualInfoBits_congr_func_cond
        ((condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨fun w ↦ (w, ()), fun _ _ ↦ rfl⟩)
        ((condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.fst, fun _ _ ↦ rfl⟩) T F
    have h0a := condMutualInfoBits_nonneg p W F (fun _ ↦ ())
    have h0b := condMutualInfoBits_nonneg p T F (fun ω ↦ (W ω, ()))
    have hTFW : condMutualInfoBits p T F W = 0 := by rw [← hcongr]; linarith
    rw [condMutualInfoBits_comm] at hTFW
    exact hTFW
  have hWF_TW : condMutualInfoBits p (fun ω ↦ (W ω, F ω)) T W = 0 := by
    have hchain := condMutualInfoBits_chain_rule p W F T W
    have hW_FW : condEntropyBits p W (fun ω ↦ (F ω, W ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.snd, fun _ _ ↦ rfl⟩
    have hWW := condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left hW_FW T
    rw [hchain, hWW, add_zero, hFTW]
  have hle : condMutualInfoBits p (fun ω ↦ (V ω, Vb ω, F ω)) T W ≤
      condMutualInfoBits p (fun ω ↦ (W ω, F ω)) T W := by
    obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p
      (fun ω ↦ (V ω, Vb ω, F ω)) (fun ω ↦ (W ω, F ω))).1 hDet
    have h1 : condEntropyBits p (fun ω ↦ ((W ω, F ω), (V ω, Vb ω, F ω)))
        (fun ω ↦ (W ω, F ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
        ⟨fun y ↦ (y, g y), fun ω hω ↦ Prod.ext rfl (hg ω hω)⟩
    have h2 : condEntropyBits p (fun ω ↦ (W ω, F ω))
        (fun ω ↦ ((W ω, F ω), (V ω, Vb ω, F ω))) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨Prod.fst, fun _ _ ↦ rfl⟩
    have hcongr := condMutualInfoBits_congr_func_left h1 h2 T W
    have hchain := condMutualInfoBits_chain_rule p (fun ω ↦ (W ω, F ω))
      (fun ω ↦ (V ω, Vb ω, F ω)) T W
    have h0 := condMutualInfoBits_nonneg p (fun ω ↦ (W ω, F ω)) T
      (fun ω ↦ ((V ω, Vb ω, F ω), W ω))
    linarith
  have h0 := condMutualInfoBits_nonneg p (fun ω ↦ (V ω, Vb ω, F ω)) T W
  linarith

private lemma supportCardRV_le_two_of_fin2 {Ω : Type*} [Fintype Ω] (p : PMF Ω)
    {f : Ω → Fin 2} {e : Fin 2 → Fin (Fintype.card Ω)} (he : Function.Injective e) :
    supportCardRV p (e ∘ f) ≤ 2 := by
  classical
  rw [supportCardRV_comp_inj_map p f he, supportCardRV_def]
  exact (Finset.card_le_univ _).trans (by simp)

private lemma supportCardRV_le_card_Ω {Ω α : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X ≤ Fintype.card Ω := by
  classical
  rw [supportCardRV_def]
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

private lemma fin_step_ne_self_of_ge2 {K : ℕ} (hK : 2 ≤ K) (i : Fin K) :
    i + ⟨1, by omega⟩ ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_add] at hv
  have hi := i.isLt
  by_cases h1 : i.1 + 1 < K
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have hk : i.1 + 1 = K := by omega
    rw [hk, Nat.mod_self] at hv; omega

private lemma inj_123Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin K × Fin L × Fin 2 ↦
      (some t.1, some t.2.1, some t.2.2.1, (none : Option (Fin L)), some t.2.2.2)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

private lemma inj_124Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin K × Fin L × Fin 2 ↦
      (some t.1, some t.2.1, (none : Option (Fin L)), some t.2.2.1, some t.2.2.2)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

private lemma inj_134Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin L × Fin L × Fin 2 ↦
      (some t.1, (none : Option (Fin K)), some t.2.1, some t.2.2.1, some t.2.2.2)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

private lemma inj_234Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin L × Fin L × Fin 2 ↦
      ((none : Option (Fin K)), some t.1, some t.2.1, some t.2.2.1, some t.2.2.2)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

private lemma inj_1234 {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin K × Fin L × Fin L ↦
      (some t.1, some t.2.1, some t.2.2.1, some t.2.2.2, (none : Option (Fin 2)))) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl

private lemma inj_13Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin L × Fin 2 ↦
      (some t.1, (none : Option (Fin K)), some t.2.1, (none : Option (Fin L)), some t.2.2)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

private lemma inj_14Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin L × Fin 2 ↦
      (some t.1, (none : Option (Fin K)), (none : Option (Fin L)), some t.2.1, some t.2.2)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

private lemma inj_23Z {K L : ℕ} : Function.Injective
    (fun t : Fin K × Fin L × Fin 2 ↦
      ((none : Option (Fin K)), some t.1, some t.2.1, (none : Option (Fin L)), some t.2.2)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

private theorem predTtori'_sat_base {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω) (B Z F : Ω → Fin 2)
      (X₁ X₂ : Ω → Fin K) (Y₁ Y₂ : Ω → Fin L)
      (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin 2),
      supportCardRV p B = 2 ∧
      supportCardRV p X₁ = K ∧ supportCardRV p X₂ = K ∧
      supportCardRV p Y₁ = L ∧ supportCardRV p Y₂ = L ∧
      supportCardRV p Z = 2 ∧
      supportCardRV p F = 2 ∧
      (∀ ω i, V ω i = (1 - W ω i) * F ω ∧ Vb ω i = W ω i * F ω) ∧
      predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
      predUnifEq p F B ∧
      let w₀ := labelBitVec 0 (gTile (grid ⟨0, by omega⟩ ⟨0, by omega⟩) 0)
      0 < condEntropyBits p F (fun ω ↦
        (maskRV V (Finset.univ.filter fun i ↦ w₀ i = 1) ω,
         maskRV Vb (Finset.univ.filter fun i ↦ w₀ i = 0) ω, W ω)) := by
  classical
  let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin 2) := ⟨0⟩
  let _ : NeZero K := ⟨by omega⟩
  let _ : NeZero L := ⟨by omega⟩
  let T := BaseTorus K L
  let pT : PMF T := PMF.uniformFintype T
  let Ω₀ := T × Fin 2
  let p₀ : PMF Ω₀ := PMF.uniformFintype Ω₀
  let X₁₀ : T → Fin K := fun t ↦ t.1
  let X₂_fn : Fin K × Fin 2 → Fin K := fun p ↦ if p.2 = 0 then p.1 else p.1 + ⟨1, by omega⟩
  let X₂₀ : T → Fin K := fun t ↦ X₂_fn (t.1, t.2.1)
  let Y₁₀ : T → Fin L := fun t ↦ t.2.2.1
  let Y₂_fn : Fin L × Fin 2 → Fin L := fun p ↦ if p.2 = 0 then p.1 else p.1 + ⟨1, by omega⟩
  let Y₂₀ : T → Fin L := fun t ↦ Y₂_fn (t.2.2.1, t.2.2.2.1)
  let Z₀ : T → Fin 2 := fun t ↦ t.2.2.2.2
  let W₀ : T → Fin (4 * D.numTiles + 1) → Fin 2 := fun t ↦
    labelBitVec t.2.2.2.2 (gTile (grid t.1 t.2.2.1) (cornerGroup t.2.1 t.2.2.2.1))
  let F₀ : Ω₀ → Fin 2 := fun tf ↦ tf.2
  let B₀ : Ω₀ → Fin 2 := fun tf ↦ tf.2
  let V₀ : Ω₀ → Fin (4 * D.numTiles + 1) → Fin 2 := fun tf c ↦ (1 - W₀ tf.1 c) * F₀ tf
  let Vb₀ : Ω₀ → Fin (4 * D.numTiles + 1) → Fin 2 := fun tf c ↦ W₀ tf.1 c * F₀ tf
  let pX₀ : PMF (Fin K × Fin 2) := PMF.uniformFintype (Fin K × Fin 2)
  let pY₀ : PMF (Fin L × Fin 2) := PMF.uniformFintype (Fin L × Fin 2)
  let pZ₀ : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
  let pXYZ := prodPMF pX₀ (prodPMF pY₀ pZ₀)
  let eT : (Fin K × Fin 2) × (Fin L × Fin 2) × Fin 2 → T :=
    fun z ↦ (z.1.1, z.1.2, z.2.1.1, z.2.1.2, z.2.2)
  have hpT_coord : pT = pXYZ.map eT := by
    ext ⟨i, bx, j, by_, z⟩
    rw [PMF.map_apply, tsum_eq_single ((i, bx), ((j, by_), z))]
    · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, PMF.uniformFintype_apply,
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
        show Fintype.card T = K * (2 * (L * (2 * 2))) from baseTorus_card K L]
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have hk_nz : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hl_nz : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [ENNReal.mul_inv (Or.inl hk_nz) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl hl_nz) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl hk_nz) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.mul_inv (Or.inl hl_nz) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · intro ⟨⟨i', bx'⟩, ⟨j', by_'⟩, z'⟩ hne
      have hne' : (i, bx, j, by_, z) ≠ (i', bx', j', by_', z') := fun h ↦ hne <| by
        cases h; rfl
      simp [eT, hne']
  have hcX := cycle_preconds_of_fin_prod hK
  have hcY := cycle_preconds_of_fin_prod hL
  have hW_laws := baseTorus_W_laws hK hL grid
  have hT_pos : 0 < Fintype.card T := by
    change 0 < Fintype.card (BaseTorus K L)
    rw [baseTorus_card]
    positivity
  let AuxSatPi := ∀ m : SatIdx D, Fin (satKU m)
  let _ : Nonempty AuxSatPi := ⟨fun _ ↦ 0⟩
  let κ : Ω₀ → PMF AuxSatPi := fun tf ↦ piPMF fun m : SatIdx D ↦
    satKernel (satS m) (satSbar m) W₀ (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m)
      (satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m) (satRFun_lt W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m)
      (satRFun_pos_of_sat W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m) tf
  let Ω₁ := Ω₀ × AuxSatPi
  let q : PMF Ω₁ := p₀.bind fun tf ↦ (κ tf).map fun a ↦ (tf, a)
  have hq_fst : q.map Prod.fst = p₀ := by
    dsimp only [q]; rw [PMF.map_bind]
    have hf : (fun tf : Ω₀ ↦ ((κ tf).map fun a ↦ (tf, a)).map Prod.fst) = PMF.pure := by
      ext tf; rw [PMF.map_comp]
      change ((κ tf).map (Function.const AuxSatPi tf)) _ = _
      rw [PMF.map_const]
    rw [hf, PMF.bind_pure]
  have hp0_eq : p₀ = prodPMF pT (PMF.uniformFintype (Fin 2)) :=
    (prodPMF_uniformFintype (α := T) (β := Fin 2)).symm
  have hp0_fst : p₀.map Prod.fst = pT := by rw [hp0_eq, prodPMF_map_fst]
  have hq_T : q.map (Prod.fst ∘ Prod.fst) = pT := by rw [← PMF.map_comp, hq_fst, hp0_fst]
  have hq_F₀ : q.map (F₀ ∘ Prod.fst) = PMF.uniformFintype (Fin 2) := by
    rw [← PMF.map_comp, hq_fst, hp0_eq, prodPMF_map_snd]
  have hunif_fin : ∀ {α : Type} [Fintype α] {m : ℕ} [NeZero m] {r : PMF α} {X : α → Fin m},
      r.map X = PMF.uniformFintype (Fin m) → IsUniformOnSupport r X ∧ supportCardRV r X = m := by
    intro α _ m _ r X hrm
    refine ⟨?_, ?_⟩
    · rw [isUniformOnSupport_def]; refine ⟨(m : ℝ≥0∞)⁻¹, fun x _ ↦ ?_⟩
      rw [hrm, PMF.uniformFintype_apply, Fintype.card_fin]
    · rw [supportCardRV_def]
      have heq : (@Finset.image α (Fin m) (Classical.decEq (Fin m)) X
          (@Finset.filter α (fun ω ↦ r ω ≠ 0) (fun ω ↦ Classical.propDecidable _) Finset.univ)) =
          Finset.univ := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hx : r.map X x ≠ 0 := by rw [hrm, PMF.uniformFintype_apply]; simp
        obtain ⟨ω, hω, hωx⟩ := (PMF.mem_support_map_iff X r x).1
          (((r.map X).mem_support_iff x).2 hx)
        exact ⟨ω, (r.mem_support_iff ω).1 hω, hωx⟩
      rw [heq, Finset.card_univ, Fintype.card_fin]
  have hq_B₀ : q.map (B₀ ∘ Prod.fst) = PMF.uniformFintype (Fin 2) := hq_F₀
  have hBF_unif := hunif_fin (r := q) (X := B₀ ∘ Prod.fst) hq_B₀
  let πX : T → Fin K × Fin 2 := fun t ↦ (t.1, t.2.1)
  let πY : T → Fin L × Fin 2 := fun t ↦ (t.2.2.1, t.2.2.2.1)
  have hπX : pT.map πX = pX₀ := by
    rw [hpT_coord, PMF.map_comp, show πX ∘ eT = Prod.fst from rfl, prodPMF_map_fst]
  have hπY : pT.map πY = pY₀ := by
    rw [hpT_coord, PMF.map_comp, show πY ∘ eT = Prod.fst ∘ Prod.snd from rfl,
      ← PMF.map_comp, prodPMF_map_snd, prodPMF_map_fst]
  have hπZ : pT.map Z₀ = pZ₀ := by
    rw [hpT_coord, PMF.map_comp, show Z₀ ∘ eT = Prod.snd ∘ Prod.snd from rfl,
      ← PMF.map_comp, prodPMF_map_snd, prodPMF_map_snd]
  have hqX := fun (X : T → Fin K) (hlaw : pT.map X = PMF.uniformFintype (Fin K)) ↦
    hunif_fin (r := q) (X := X ∘ Prod.fst ∘ Prod.fst) (by rw [← PMF.map_comp, hq_T, hlaw])
  have hqY := fun (Y : T → Fin L) (hlaw : pT.map Y = PMF.uniformFintype (Fin L)) ↦
    hunif_fin (r := q) (X := Y ∘ Prod.fst ∘ Prod.fst) (by rw [← PMF.map_comp, hq_T, hlaw])
  have hqU_X : q.map ((fun p : Fin K × Fin 2 ↦ p.2) ∘ πX ∘ Prod.fst ∘ Prod.fst) = pZ₀ := by
    rw [← PMF.map_comp, ← PMF.map_comp, hq_T, hπX, hcX.2.2.1]
  have hqU_Y : q.map ((fun p : Fin L × Fin 2 ↦ p.2) ∘ πY ∘ Prod.fst ∘ Prod.fst) = pZ₀ := by
    rw [← PMF.map_comp, ← PMF.map_comp, hq_T, hπY, hcY.2.2.1]
  have hqUX_u := hunif_fin hqU_X
  have hqUY_u := hunif_fin hqU_Y
  have hqX1 := hqX X₁₀ (by rw [show X₁₀ = Prod.fst ∘ πX from rfl, ← PMF.map_comp, hπX]; exact hcX.1)
  have hqX2 := hqX X₂₀ (by
    rw [show X₂₀ = X₂_fn ∘ πX from rfl, ← PMF.map_comp, hπX]; exact hcX.2.1)
  have hqY1 := hqY Y₁₀ (by rw [show Y₁₀ = Prod.fst ∘ πY from rfl, ← PMF.map_comp, hπY]; exact hcY.1)
  have hqY2 := hqY Y₂₀ (by
    rw [show Y₂₀ = Y₂_fn ∘ πY from rfl, ← PMF.map_comp, hπY]; exact hcY.2.1)
  have hqZ := hunif_fin (r := q) (X := Z₀ ∘ Prod.fst ∘ Prod.fst) (by rw [← PMF.map_comp, hq_T, hπZ])
  have hq_πX : q.map (πX ∘ Prod.fst ∘ Prod.fst) = pX₀ := by rw [← PMF.map_comp, hq_T, hπX]
  have hq_πY : q.map (πY ∘ Prod.fst ∘ Prod.fst) = pY₀ := by rw [← PMF.map_comp, hq_T, hπY]
  have gCyX := predCycs_lift hBF_unif.1 hBF_unif.2 hqX1.1 hqX2.1 hqUX_u.1 hqUX_u.2
    ((mutualInfoBits_comp_map_eq_zero hq_πX (fun p : Fin K × Fin 2 ↦ p.1)
      (fun p ↦ p.2)).2 hcX.2.2.2.1)
    ((mutualInfoBits_comp_map_eq_zero hq_πX X₂_fn (fun p ↦ p.2)).2 hcX.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πX (fun p : Fin K × Fin 2 ↦ p.1)
      (fun p ↦ (X₂_fn p, p.2))).2 hcX.2.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πX X₂_fn
      (fun p ↦ (p.1, p.2))).2 hcX.2.2.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πX (fun p : Fin K × Fin 2 ↦ p.2)
      (fun p ↦ (p.1, X₂_fn p))).2 hcX.2.2.2.2.2.2.2)
  have gCyY := predCycs_lift hBF_unif.1 hBF_unif.2 hqY1.1 hqY2.1 hqUY_u.1 hqUY_u.2
    ((mutualInfoBits_comp_map_eq_zero hq_πY (fun p : Fin L × Fin 2 ↦ p.1)
      (fun p ↦ p.2)).2 hcY.2.2.2.1)
    ((mutualInfoBits_comp_map_eq_zero hq_πY Y₂_fn (fun p ↦ p.2)).2 hcY.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πY (fun p : Fin L × Fin 2 ↦ p.1)
      (fun p ↦ (Y₂_fn p, p.2))).2 hcY.2.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πY Y₂_fn
      (fun p ↦ (p.1, p.2))).2 hcY.2.2.2.2.2.2.1)
    ((condEntropyBits_comp_map_eq_zero hq_πY (fun p : Fin L × Fin 2 ↦ p.2)
      (fun p ↦ (p.1, Y₂_fn p))).2 hcY.2.2.2.2.2.2.2)
  have gZ := predUnifK_lift hBF_unif.1 hBF_unif.2 2 unifRat2 unifRat3 hqZ.1 hqZ.2
  have gCol := predCol'_lift hBF_unif.1 hBF_unif.2 (W₀ ∘ Prod.fst ∘ Prod.fst)
    (fun c ↦ by
      rw [show (fun ω ↦ (W₀ ∘ Prod.fst ∘ Prod.fst) ω c) =
          (fun t ↦ W₀ t c) ∘ (Prod.fst ∘ Prod.fst) from rfl, ← PMF.map_comp, hq_T]
      exact hW_laws.1 c)
    (fun z _ ↦ hW_laws.2 z.1.1) (F₀ ∘ Prod.fst) hq_F₀
    ((mutualInfoBits_comp_map_eq_zero hq_fst (W₀ ∘ Prod.fst) F₀).2
      (by rw [hp0_eq]; exact mutualInfoBits_prodPMF_fst_snd pT _ W₀ id))
  have gFB := predUnifEq_lift hBF_unif.1 hBF_unif.1 rfl
  have hq_sat_coup := fun m : SatIdx D ↦ satKernel_coupling hT_pos (satS m) (satSbar m) W₀
    (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m) (satL m)
    (satRFun W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m) (satRFun_lt W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m)
    (baseTorus_fibers hK hL grid hper m) (satRFun_pos_of_sat W₀ X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m)
    κ (fun a ↦ a m) (fun tf ↦ piPMF_map_eval _ m)
  let satLo : ∀ m : SatIdx D, UnifRatParams (satKU m) := fun m ↦
    match m with
    | Sum.inl _ => unifRat2
    | Sum.inr (Sum.inl _) => unifRat3
    | Sum.inr (Sum.inr (Sum.inl _)) => unifRat3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => unifRat3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => unifRat105
  let satHi : ∀ m : SatIdx D, UnifRatParams (satKU m + 1) := fun m ↦
    match m with
    | Sum.inl _ => unifRat3
    | Sum.inr (Sum.inl _) => unifRat4
    | Sum.inr (Sum.inr (Sum.inl _)) => unifRat4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => unifRat4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => unifRat106
  have gSat := fun m : SatIdx D ↦
    predUnifK_lift hBF_unif.1 hBF_unif.2 (satKU m) (satLo m) (satHi m)
      (hunif_fin (hq_sat_coup m).1).1 (hunif_fin (hq_sat_coup m).1).2
  obtain ⟨ACX, hFinCX, hNECX, sCyX⟩ := gCyX
  obtain ⟨ACY, hFinCY, hNECY, sCyY⟩ := gCyY
  obtain ⟨AZ, hFinZ, hNEZ, sZ⟩ := gZ
  obtain ⟨ACol, hFinCol, hNECol, sCol⟩ := gCol
  obtain ⟨AFB, hFinFB, hNEFB, sFB⟩ := gFB
  have hSat_ex : ∃ (ASat : SatIdx D → Type) (hFS : ∀ m, Fintype (ASat m))
      (_ : ∀ m, Nonempty (ASat m)), ∀ m : SatIdx D,
      predUnifK (prodPMF q (PMF.uniformFintype (ASat m))) ((B₀ ∘ Prod.fst) ∘ Prod.fst)
        (satKU m) (satLo m) (satHi m) ((fun z ↦ z.2 m) ∘ Prod.fst) :=
    ⟨fun m ↦ Classical.choose (gSat m), fun m ↦ Classical.choose (Classical.choose_spec (gSat m)),
     fun m ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (gSat m))),
     fun m ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (gSat m)))⟩
  obtain ⟨ASat, hFinSat, hNESat, sSat⟩ := hSat_ex
  let _ : Nonempty ACX := hNECX
  let _ : Nonempty ACY := hNECY
  let _ : Nonempty AZ := hNEZ
  let _ : Nonempty ACol := hNECol
  let _ : Nonempty AFB := hNEFB
  let _ : ∀ m, Nonempty (ASat m) := hNESat
  let _ : Fintype ACX := hFinCX
  let _ : Fintype ACY := hFinCY
  let _ : Fintype AZ := hFinZ
  let _ : Fintype ACol := hFinCol
  let _ : Fintype AFB := hFinFB
  let _ : ∀ m, Fintype (ASat m) := hFinSat
  let _ : DecidableEq (SatIdx D) := inferInstance
  let _ : Fintype (SatIdx D) := inferInstance
  let _ : Fintype AuxSatPi := inferInstance
  let _ : Fintype (∀ m : SatIdx D, ASat m) := inferInstance
  let _ : Fintype Ω₁ := inferInstance
  let AuxAll := ACX × ACY × AZ × ACol × AFB × (∀ m : SatIdx D, ASat m)
  let _ : Fintype AuxAll := inferInstance
  let Ω := Ω₁ × AuxAll
  let _ : Fintype Ω := inferInstance
  let p : PMF Ω := prodPMF q (PMF.uniformFintype AuxAll)
  have hΩ_le : ∀ {A : Type} [Fintype A] [Nonempty A] (proj : AuxAll → A),
      (PMF.uniformFintype AuxAll).map proj = PMF.uniformFintype A →
      p.map (fun z : Ω ↦ (z.1, proj z.2)) = prodPMF q (PMF.uniformFintype A) ∧
      Fintype.card (Ω₁ × A) ≤ Fintype.card Ω := fun {A} _ _ proj hproj ↦ by
    refine ⟨?_, ?_⟩
    · rw [show (fun z : Ω ↦ (z.1, proj z.2)) = (fun z : Ω₁ × AuxAll ↦ (id z.1, proj z.2)) from rfl,
        prodPMF_map_prod, PMF.map_id, hproj]
    · have hcard : Fintype.card A ≤ Fintype.card AuxAll := by
        refine Fintype.card_le_of_surjective proj fun a ↦ ?_
        have ha : (PMF.uniformFintype A) a ≠ 0 := by simp [PMF.uniformFintype_apply]
        obtain ⟨x, _, hx⟩ := (PMF.mem_support_map_iff proj _ a).1
          (((PMF.uniformFintype AuxAll).map proj).mem_support_iff a |>.2 (by rwa [hproj]))
        exact ⟨x, hx⟩
      calc Fintype.card (Ω₁ × A)
          = Fintype.card Ω₁ * Fintype.card A := Fintype.card_prod _ _
        _ ≤ Fintype.card Ω₁ * Fintype.card AuxAll := Nat.mul_le_mul_left _ hcard
        _ = Fintype.card Ω := (Fintype.card_prod _ _).symm
  have huf_fst : ∀ {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B],
      (PMF.uniformFintype (A × B)).map Prod.fst = PMF.uniformFintype A := by
    intro A B _ _ _ _; rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_fst]
  have huf_snd : ∀ {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B],
      (PMF.uniformFintype (A × B)).map Prod.snd = PMF.uniformFintype B := by
    intro A B _ _ _ _; rw [← prodPMF_uniformFintype (α := A) (β := B), prodPMF_map_snd]
  have ⟨hπCX, hcCX⟩ := hΩ_le (fun a : AuxAll ↦ a.1) huf_fst
  have ⟨hπCY, hcCY⟩ := hΩ_le (fun a : AuxAll ↦ a.2.1) (by
    rw [show (fun a : AuxAll ↦ a.2.1) = Prod.fst ∘ Prod.snd from rfl, ← PMF.map_comp,
      huf_snd, huf_fst])
  have ⟨hπZ, hcZ⟩ := hΩ_le (fun a : AuxAll ↦ a.2.2.1) (by
    rw [show (fun a : AuxAll ↦ a.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd from rfl,
      ← PMF.map_comp, ← PMF.map_comp, huf_snd, huf_snd, huf_fst])
  have ⟨hπCol, hcCol⟩ := hΩ_le (fun a : AuxAll ↦ a.2.2.2.1) (by
    rw [show (fun a : AuxAll ↦ a.2.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
      ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, huf_snd, huf_snd, huf_snd, huf_fst])
  have ⟨hπFB, hcFB⟩ := hΩ_le (fun a : AuxAll ↦ a.2.2.2.2.1) (by
    rw [show (fun a : AuxAll ↦ a.2.2.2.2.1) =
        Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd from rfl,
      ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
      huf_snd, huf_snd, huf_snd, huf_snd, huf_fst])
  have hπSat_all : ∀ m : SatIdx D,
      p.map (fun z : Ω ↦ (z.1, z.2.2.2.2.2.2 m)) = prodPMF q (PMF.uniformFintype (ASat m)) ∧
      Fintype.card (Ω₁ × ASat m) ≤ Fintype.card Ω := fun m ↦
    hΩ_le (fun a : AuxAll ↦ a.2.2.2.2.2 m) (by
      rw [show (fun a : AuxAll ↦ a.2.2.2.2.2 m) =
          (fun f : ∀ m', ASat m' ↦ f m) ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd
            from rfl,
        ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
        huf_snd, huf_snd, huf_snd, huf_snd, huf_snd, uniformFintype_pi_map_eval])
  have hSat_le : ∀ m : SatIdx D, satKU m ≤ Fintype.card Ω := fun m ↦ by
    have hm1 : satKU m ≤ Fintype.card AuxSatPi := by
      rw [Fintype.card_pi]
      have hs := Finset.single_le_prod (f := fun m' : SatIdx D ↦ Fintype.card (Fin (satKU m')))
        (fun m' _ ↦ show 1 ≤ Fintype.card (Fin (satKU m')) from by
          rw [Fintype.card_fin]; exact NeZero.pos (satKU m'))
        (Finset.mem_univ m)
      rw [Fintype.card_fin] at hs
      exact hs
    have h1 : Fintype.card AuxSatPi ≤ Fintype.card Ω₁ := by
      calc Fintype.card AuxSatPi ≤ Fintype.card Ω₀ * Fintype.card AuxSatPi :=
            Nat.le_mul_of_pos_left _ Fintype.card_pos
        _ = Fintype.card Ω₁ := (Fintype.card_prod _ _).symm
    have h2 : Fintype.card Ω₁ ≤ Fintype.card Ω := by
      calc Fintype.card Ω₁ ≤ Fintype.card Ω₁ * Fintype.card AuxAll :=
            Nat.le_mul_of_pos_right _ Fintype.card_pos
        _ = Fintype.card Ω := (Fintype.card_prod _ _).symm
    exact hm1.trans (h1.trans h2)
  let X₁ : Ω → Fin K := (X₁₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let X₂ : Ω → Fin K := (X₂₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let Y₁ : Ω → Fin L := (Y₁₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let Y₂ : Ω → Fin L := (Y₂₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let Z : Ω → Fin 2 := (Z₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let B : Ω → Fin 2 := (B₀ ∘ Prod.fst) ∘ Prod.fst
  let F : Ω → Fin 2 := (F₀ ∘ Prod.fst) ∘ Prod.fst
  let W : Ω → Fin (4 * D.numTiles + 1) → Fin 2 := (W₀ ∘ Prod.fst ∘ Prod.fst) ∘ Prod.fst
  let V : Ω → Fin (4 * D.numTiles + 1) → Fin 2 := V₀ ∘ Prod.fst ∘ Prod.fst
  let Vb : Ω → Fin (4 * D.numTiles + 1) → Fin 2 := Vb₀ ∘ Prod.fst ∘ Prod.fst
  have hp_fst : p.map Prod.fst = q := prodPMF_map_fst q _
  have hp_T : p.map (Prod.fst ∘ Prod.fst ∘ Prod.fst) = pT := by
    rw [show (Prod.fst ∘ Prod.fst ∘ Prod.fst : Ω → T) = (Prod.fst ∘ Prod.fst) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hp_fst, hq_T]
  have hp_XYZ : p.map (fun ω ↦ (Prod.fst ∘ Prod.fst ∘ Prod.fst) ω) = pXYZ.map eT := by
    rwa [← hpT_coord]
  have hTori_base : predTori' p B X₁ X₂ Y₁ Y₂ Z := by
    rw [predTori'_def]
    let fX : Fin K × Fin 2 → Fin K × Fin K := fun x ↦ (x.1, X₂_fn x)
    let fY : Fin L × Fin 2 → Fin L × Fin L := fun y ↦ (y.1, Y₂_fn y)
    have hXY_Z : mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) Z = 0 := by
      refine (mutualInfoBits_comp_map_eq_zero hp_XYZ
        (fun t : T ↦ ((X₁₀ t, X₂₀ t), (Y₁₀ t, Y₂₀ t))) Z₀).2 ?_
      refine (mutualInfoBits_comp_map_eq_zero (rfl : pXYZ.map eT = pXYZ.map eT) _ _).1 ?_
      refine (mutualInfoBits_comp_map_eq_zero (prodPMF_assoc_12_3 pX₀ pY₀ pZ₀)
        (fun z ↦ (fX z.1, fY z.2.1)) (fun z ↦ z.2.2)).1 ?_
      exact mutualInfoBits_prodPMF_fst_snd (prodPMF pX₀ pY₀) pZ₀
        (fun xy ↦ (fX xy.1, fY xy.2)) id
    have hXZ_Y : mutualInfoBits p (fun ω ↦ ((X₁ ω, X₂ ω), Z ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) = 0 := by
      refine (mutualInfoBits_comp_map_eq_zero hp_XYZ
        (fun t : T ↦ ((X₁₀ t, X₂₀ t), Z₀ t)) (fun t ↦ (Y₁₀ t, Y₂₀ t))).2 ?_
      refine (mutualInfoBits_comp_map_eq_zero (rfl : pXYZ.map eT = pXYZ.map eT) _ _).1 ?_
      refine (mutualInfoBits_comp_map_eq_zero (prodPMF_assoc_13_2 pX₀ pY₀ pZ₀)
        (fun z ↦ (fX z.1, z.2.2)) (fun z ↦ fY z.2.1)).1 ?_
      exact mutualInfoBits_prodPMF_fst_snd (prodPMF pX₀ pZ₀) pY₀
        (fun xz ↦ (fX xz.1, xz.2)) fY
    have hYZ_X : mutualInfoBits p (fun ω ↦ ((Y₁ ω, Y₂ ω), Z ω)) (fun ω ↦ (X₁ ω, X₂ ω)) = 0 := by
      refine (mutualInfoBits_comp_map_eq_zero hp_XYZ
        (fun t : T ↦ ((Y₁₀ t, Y₂₀ t), Z₀ t)) (fun t ↦ (X₁₀ t, X₂₀ t))).2 ?_
      refine (mutualInfoBits_comp_map_eq_zero (rfl : pXYZ.map eT = pXYZ.map eT) _ _).1 ?_
      exact mutualInfoBits_symm_zero
        (mutualInfoBits_prodPMF_fst_snd pX₀ (prodPMF pY₀ pZ₀) fX (fun yz ↦ (fY yz.1, yz.2)))
    exact ⟨predCycs_comp_map hπCX hcCX sCyX, predCycs_comp_map hπCY hcCY sCyY,
      predUnifK_comp_map hπZ hcZ sZ, hXY_Z, hXZ_Y, hYZ_X⟩
  have hCold_base : predCold p B (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) W V Vb F := by
    rw [predCold_def]
    let invT : Fin K × Fin K × Fin L × Fin L × Fin 2 → T :=
      fun ⟨x1, x2, y1, y2, z⟩ ↦ (x1, if x2 = x1 then 0 else 1, y1, if y2 = y1 then 0 else 1, z)
    have hWT : condEntropyBits p W (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
        ⟨fun t ↦ W₀ (invT t), fun ω _ ↦ congrArg W₀ <| by
          rcases ω with ⟨⟨⟨⟨a, bx, b, by_, z⟩, _⟩, _⟩, _⟩
          dsimp only [W, X₁, X₂, Y₁, Y₂, Z, invT, X₁₀, X₂₀, Y₁₀, Y₂₀, Z₀, X₂_fn, Y₂_fn]
          rcases fin_two_cases_tlift bx with rfl | rfl <;>
            rcases fin_two_cases_tlift by_ with rfl | rfl <;>
            simp [show ((1 : Fin 2) = 0) ↔ False by decide,
              fin_step_ne_self_of_ge2 hK, fin_step_ne_self_of_ge2 hL]⟩
    have hFT : mutualInfoBits p F (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) = 0 := by
      have hp0_map : p.map (Prod.fst ∘ Prod.fst) = p₀ := by rw [← PMF.map_comp, hp_fst, hq_fst]
      refine (mutualInfoBits_comp_map_eq_zero hp0_map F₀
        (fun tf : Ω₀ ↦ (X₁₀ tf.1, X₂₀ tf.1, Y₁₀ tf.1, Y₂₀ tf.1, Z₀ tf.1))).2 ?_
      rw [hp0_eq]
      exact mutualInfoBits_symm_zero (mutualInfoBits_prodPMF_fst_snd pT _
        (fun t ↦ (X₁₀ t, X₂₀ t, Y₁₀ t, Y₂₀ t, Z₀ t)) id)
    have hDet : condEntropyBits p (fun ω ↦ (V ω, Vb ω, F ω)) (fun ω ↦ (W ω, F ω)) = 0 :=
      (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
        ⟨fun ⟨w, f⟩ ↦ (fun c ↦ (1 - w c) * f, fun c ↦ w c * f, f), fun _ _ ↦ rfl⟩
    exact ⟨predCol'_comp_map hπCol hcCol sCol, hWT, condMutualInfoBits_cold_of_det hWT hFT hDet⟩
  have hSat_base : ∀ m : SatIdx D,
      predSatBase p B (satKU m) (satLo m) (satHi m) (satS m) (satSbar m)
        (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst) V Vb F := fun m ↦ by
    have ⟨hπS, hcS⟩ := hπSat_all m
    let Um : Ω → Fin (satKU m) := fun ω ↦ ω.1.2 m
    have hUK : predUnifK p B (satKU m) (satLo m) (satHi m) Um :=
      predUnifK_comp_map hπS hcS (sSat m)
    have hcUm : supportCardRV p Um = satKU m := by
      change supportCardRV p ((fun z : Ω₁ ↦ z.2 m) ∘ Prod.fst) = satKU m
      rw [supportCardRV_comp_map hp_fst]
      exact (hunif_fin (hq_sat_coup m).1).2
    let eS := Fin.castLE (hSat_le m)
    have heS : Function.Injective eS := Fin.castLE_injective (hSat_le m)
    have hMI := (mutualInfoBits_comp_map_eq_zero hp_fst (fun z : Ω₁ ↦ z.2 m)
      (fun z ↦ (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m z.1.1,
        maskRV V₀ (satS m) z.1, maskRV Vb₀ (satSbar m) z.1))).2 (hq_sat_coup m).2.1
    have hCE := (condEntropyBits_comp_map_eq_zero hp_fst (fun z : Ω₁ ↦ z.1.2)
      (fun z ↦ (maskRV V₀ (satS m) z.1, maskRV Vb₀ (satSbar m) z.1,
        satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m z.1.1, z.2 m))).2 (hq_sat_coup m).2.2
    rw [mutualInfoBits_def, show ((fun z : Ω₁ ↦ z.2 m) ∘ Prod.fst) = Um from rfl,
      ← condMutualInfoBits_comp_inj_left p Um _ _ heS, ← mutualInfoBits_def] at hMI
    have he4 : Function.Injective (fun t : (Fin (4 * D.numTiles + 1) → Option (Fin 2)) ×
        (Fin (4 * D.numTiles + 1) → Option (Fin 2)) × ECod K L × Fin (satKU m) ↦
        (t.1, t.2.1, t.2.2.1, eS t.2.2.2)) :=
      Function.injective_id.prodMap
        (Function.injective_id.prodMap (Function.injective_id.prodMap heS))
    rw [show ((fun z : Ω₁ ↦ z.1.2) ∘ Prod.fst) = F from rfl,
      ← condEntropyBits_comp_inj_right p F _ he4] at hCE
    have hmV : ∀ ω : Ω, maskRV V (satS m) ω = maskRV V₀ (satS m) ω.1.1 := fun ω ↦
      funext fun i ↦ by by_cases hi : i ∈ satS m <;> simp [maskRV_apply, V, hi]
    have hmVb : ∀ ω : Ω, maskRV Vb (satSbar m) ω = maskRV Vb₀ (satSbar m) ω.1.1 := fun ω ↦
      funext fun i ↦ by by_cases hi : i ∈ satSbar m <;> simp [maskRV_apply, Vb, hi]
    have hEq1 : (fun ω : Ω ↦ ((satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst) ω,
          maskRV V (satS m) ω, maskRV Vb (satSbar m) ω)) =
        (fun z : Ω₁ ↦ (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m z.1.1,
          maskRV V₀ (satS m) z.1, maskRV Vb₀ (satSbar m) z.1)) ∘ Prod.fst :=
      funext fun ω ↦ Prod.ext rfl (Prod.ext (hmV ω) (hmVb ω))
    have hEq2 : (fun ω : Ω ↦ (maskRV V (satS m) ω, maskRV Vb (satSbar m) ω,
          (satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst) ω, (eS ∘ Um) ω)) =
        (fun t : (Fin (4 * D.numTiles + 1) → Option (Fin 2)) ×
            (Fin (4 * D.numTiles + 1) → Option (Fin 2)) × ECod K L × Fin (satKU m) ↦
            (t.1, t.2.1, t.2.2.1, eS t.2.2.2)) ∘
          (fun z : Ω₁ ↦ (maskRV V₀ (satS m) z.1, maskRV Vb₀ (satSbar m) z.1,
            satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m z.1.1, z.2 m)) ∘ Prod.fst :=
      funext fun ω ↦ Prod.ext (hmV ω) (Prod.ext (hmVb ω) (Prod.ext rfl rfl))
    rw [predSatBase_def]
    refine ⟨eS ∘ Um, ?_, predUnifK_comp_inj hUK Function.injective_id heS, ?_, ?_⟩
    · rw [supportCardRV_comp_inj_map p Um heS, hcUm]
    · rw [hEq1]; exact hMI
    · rw [hEq2]; exact hCE
  have hSat_proj : ∀ (m : SatIdx D) {αE : Type} [Fintype αE] (E : Ω → αE)
      (φ : αE → ECod K L), Function.Injective φ →
      satE X₁₀ X₂₀ Y₁₀ Y₂₀ Z₀ m ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst = φ ∘ E →
      predSatBase p B (satKU m) (satLo m) (satHi m) (satS m) (satSbar m) E V Vb F :=
    fun m _ _ E φ hφ hE ↦ predSatBase_of_comp_E hφ hE (hSat_base m)
  have hOt_base : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F := by
    rw [predOtori'_def, predCtori'_def]
    refine ⟨⟨hTori_base, hCold_base⟩,
      hSat_proj (Sum.inl 0) (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) _ inj_123Z rfl,
      hSat_proj (Sum.inl 1) (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) _ inj_124Z rfl,
      hSat_proj (Sum.inl 2) (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_134Z rfl,
      hSat_proj (Sum.inl 3) (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_234Z rfl,
      fun j₁ j₂ hj ↦ ⟨
        hSat_proj (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 0)))
          (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) _ inj_123Z rfl,
        hSat_proj (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 1)))
          (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) _ inj_124Z rfl,
        hSat_proj (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 2)))
          (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Z ω)) _ inj_123Z rfl,
        hSat_proj (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 3)))
          (fun ω ↦ (X₁ ω, X₂ ω, Y₂ ω, Z ω)) _ inj_124Z rfl⟩,
      fun j₁ j₂ hj ↦ ⟨
        hSat_proj (Sum.inr (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 0))))
          (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_134Z rfl,
        hSat_proj (Sum.inr (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 1))))
          (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_234Z rfl,
        hSat_proj (Sum.inr (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 2))))
          (fun ω ↦ (X₁ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_134Z rfl,
        hSat_proj (Sum.inr (Sum.inr (Sum.inl (⟨(j₁, j₂), hj⟩, 3))))
          (fun ω ↦ (X₂ ω, Y₁ ω, Y₂ ω, Z ω)) _ inj_234Z rfl⟩,
      hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inl true))))
        (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) _ inj_1234 rfl,
      hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inl false))))
        (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω)) _ inj_1234 rfl⟩
  have hBody_base : predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F := by
    rw [predTtori'Body_def]
    refine ⟨hOt_base,
      fun t₀ t₁ t₂ t₃ ht ↦
        ⟨hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            (⟨(t₀, t₁, t₂, t₃), ht⟩, false)))))) (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) _ inj_13Z rfl,
         hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            (⟨(t₀, t₁, t₂, t₃), ht⟩, true)))))) (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) _ inj_13Z rfl⟩,
      fun t₀ t₁ t₂ t₃ ht ↦
        ⟨hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            (⟨(t₀, t₁, t₂, t₃), ht⟩, false))))))) (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) _ inj_14Z rfl,
         hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
            (⟨(t₀, t₁, t₂, t₃), ht⟩, true))))))) (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) _ inj_14Z rfl⟩,
      fun t₀ t₁ t₂ t₃ ht ↦
        ⟨hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (⟨(t₀, t₁, t₂, t₃), ht⟩, false))))))) (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) _ inj_23Z rfl,
         hSat_proj (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (⟨(t₀, t₁, t₂, t₃), ht⟩, true))))))) (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) _ inj_23Z rfl⟩⟩
  have hFB_base : predUnifEq p F B := predUnifEq_comp_map hπFB hcFB sFB
  have hw₀_pos :
      let w₀ := labelBitVec 0 (gTile (grid ⟨0, by omega⟩ ⟨0, by omega⟩) 0)
      0 < condEntropyBits p F (fun ω ↦
        (maskRV V (Finset.univ.filter fun i ↦ w₀ i = 1) ω,
         maskRV Vb (Finset.univ.filter fun i ↦ w₀ i = 0) ω, W ω)) := by
    intro w₀
    have hF_p : p.map (id ∘ F) = PMF.uniformFintype (Fin 2) := by
      rw [Function.id_comp, show F = (F₀ ∘ Prod.fst) ∘ Prod.fst from rfl,
        ← PMF.map_comp, hp_fst, hq_F₀]
    have hWF_p : mutualInfoBits p W F = 0 := by
      have hp0_map : p.map (Prod.fst ∘ Prod.fst) = p₀ := by rw [← PMF.map_comp, hp_fst, hq_fst]
      refine (mutualInfoBits_comp_map_eq_zero hp0_map (W₀ ∘ Prod.fst) F₀).2 ?_
      rw [hp0_eq]; exact mutualInfoBits_prodPMF_fst_snd pT _ W₀ id
    have hcor := cor_sat (W := W) (V := V) (Vb := Vb) (F := F)
      (φF := id) (φW := fun _ ↦ id) (φV := fun _ ↦ id) (φVb := fun _ ↦ id)
      (fun _ _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ _ h ↦ h)
      (fun _ _ _ _ _ h ↦ h) hF_p hWF_p (fun _ _ _ ↦ ⟨rfl, rfl⟩) w₀
    rw [hcor]
    have hW_eq : (fun ω i ↦ id (W ω i)) = W₀ ∘ (Prod.fst ∘ Prod.fst ∘ Prod.fst) := rfl
    rw [hW_eq, ← PMF.map_comp, hp_T]
    let t₀ : T := (⟨0, by omega⟩, 0, ⟨0, by omega⟩, 0, 0)
    have ht₀ : W₀ t₀ = w₀ := by dsimp only [W₀, t₀, w₀]; rw [cornerGroup_00]
    have hnz : pT.map W₀ w₀ ≠ 0 := by
      refine ((pT.map W₀).mem_support_iff w₀).1 ((PMF.mem_support_map_iff W₀ pT w₀).2 ?_)
      exact ⟨t₀, (pT.mem_support_iff t₀).2 (by simp [pT, PMF.uniformFintype_apply]), ht₀⟩
    exact ENNReal.toReal_pos hnz ((pT.map W₀).apply_ne_top w₀)
  refine ⟨Ω, inferInstance, p, B, Z, F, X₁, X₂, Y₁, Y₂, W, V, Vb, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ ⟨rfl, rfl⟩, hBody_base, hFB_base, hw₀_pos⟩
  · rw [supportCardRV_comp_map hp_fst, hBF_unif.2]
  · rw [supportCardRV_comp_map hp_fst, hqX1.2]
  · rw [supportCardRV_comp_map hp_fst, hqX2.2]
  · rw [supportCardRV_comp_map hp_fst, hqY1.2]
  · rw [supportCardRV_comp_map hp_fst, hqY2.2]
  · rw [supportCardRV_comp_map hp_fst, hqZ.2]
  · rw [supportCardRV_comp_map hp_fst, hBF_unif.2]

/-- Constructive witness lift for `predTtori'Body` + `predUnifEq F B` + positive conditional
entropy at a periodic `K × L` tiling (`2 ≤ K`, `2 ≤ L`) anchored at `grid 0 0`
(`Section 4.6–4.7`, lines 1072, 1105–1131). -/
theorem predTtori'_sat_at {D : TilingSystem} {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω)
      (B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω))
      (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin (Fintype.card Ω)),
      supportCardRV p B = 2 ∧
      supportCardRV p X₁ = K ∧ supportCardRV p X₂ = K ∧
      supportCardRV p Y₁ = L ∧ supportCardRV p Y₂ = L ∧
      supportCardRV p Z = 2 ∧
      (∀ i, supportCardRV p (fun ω ↦ W ω i) ≤ 2 ∧
        supportCardRV p (fun ω ↦ V ω i) ≤ 2 ∧
        supportCardRV p (fun ω ↦ Vb ω i) ≤ 2) ∧
      supportCardRV p F = 2 ∧
      predTtori'Body D p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
      predUnifEq p F B ∧
      let w₀ := labelBitVec 0 (gTile (grid ⟨0, by omega⟩ ⟨0, by omega⟩) 0)
      0 < condEntropyBits p F (fun ω ↦
        (maskRV V (Finset.univ.filter fun i ↦ w₀ i = 1) ω,
         maskRV Vb (Finset.univ.filter fun i ↦ w₀ i = 0) ω, W ω)) := by
  obtain ⟨Ω, hF, p, B, Z, F, X₁, X₂, Y₁, Y₂, W, V, Vb,
    hcB, hcX1, hcX2, hcY1, hcY2, hcZ, hcF, _, hBody, hFB, hw₀_pos⟩ :=
    predTtori'_sat_base hK hL grid hper
  have h2_le : 2 ≤ Fintype.card Ω := hcB ▸ supportCardRV_le_card_Ω p B
  have hK_le : K ≤ Fintype.card Ω := hcX1 ▸ supportCardRV_le_card_Ω p X₁
  have hL_le : L ≤ Fintype.card Ω := hcY1 ▸ supportCardRV_le_card_Ω p Y₁
  let e2 : Fin 2 → Fin (Fintype.card Ω) := Fin.castLE h2_le
  let eK : Fin K → Fin (Fintype.card Ω) := Fin.castLE hK_le
  let eL : Fin L → Fin (Fintype.card Ω) := Fin.castLE hL_le
  have he2 : Function.Injective e2 := Fin.castLE_injective h2_le
  have heK : Function.Injective eK := Fin.castLE_injective hK_le
  have heL : Function.Injective eL := Fin.castLE_injective hL_le
  refine ⟨Ω, hF, p, e2 ∘ B, eK ∘ X₁, eK ∘ X₂, eL ∘ Y₁, eL ∘ Y₂, e2 ∘ Z, e2 ∘ F,
    fun ω i ↦ e2 (W ω i), fun ω i ↦ e2 (V ω i), fun ω i ↦ e2 (Vb ω i),
    ?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [supportCardRV_comp_inj_map p B he2, hcB]
  · rw [supportCardRV_comp_inj_map p X₁ heK, hcX1]
  · rw [supportCardRV_comp_inj_map p X₂ heK, hcX2]
  · rw [supportCardRV_comp_inj_map p Y₁ heL, hcY1]
  · rw [supportCardRV_comp_inj_map p Y₂ heL, hcY2]
  · rw [supportCardRV_comp_inj_map p Z he2, hcZ]
  · exact supportCardRV_le_two_of_fin2 (f := fun ω ↦ W ω i) p he2
  · exact supportCardRV_le_two_of_fin2 (f := fun ω ↦ V ω i) p he2
  · exact supportCardRV_le_two_of_fin2 (f := fun ω ↦ Vb ω i) p he2
  · rw [supportCardRV_comp_inj_map p F he2, hcF]
  · exact predTtori'Body_comp_inj hBody he2 heK heK heL heL he2 he2 he2 he2 he2
  · exact predUnifEq_comp_inj hFB he2 he2
  · intro w₀
    refine lt_of_le_of_ne (condEntropyBits_nonneg _ _ _) fun h0 ↦ hw₀_pos.ne' ?_
    have hmV : Function.Injective (fun (m : Fin (4 * D.numTiles + 1) → Option (Fin 2)) i ↦
        Option.map e2 (m i)) :=
      fun _ _ h ↦ funext fun i ↦ Option.map_injective he2 (congrFun h i)
    have hmW : Function.Injective
        (fun (w : Fin (4 * D.numTiles + 1) → Fin 2) i ↦ e2 (w i)) :=
      fun _ _ h ↦ funext fun i ↦ he2 (congrFun h i)
    let g := fun t : (Fin (4 * D.numTiles + 1) → Option (Fin 2)) ×
        (Fin (4 * D.numTiles + 1) → Option (Fin 2)) ×
        (Fin (4 * D.numTiles + 1) → Fin 2) ↦
      ((fun i ↦ Option.map e2 (t.1 i)), (fun i ↦ Option.map e2 (t.2.1 i)),
       (fun i ↦ e2 (t.2.2 i)))
    have hg : Function.Injective g := hmV.prodMap (hmV.prodMap hmW)
    have hcomp : (fun ω ↦
        (maskRV (fun ω i ↦ e2 (V ω i)) (Finset.univ.filter fun i ↦ w₀ i = 1) ω,
         maskRV (fun ω i ↦ e2 (Vb ω i)) (Finset.univ.filter fun i ↦ w₀ i = 0) ω,
         fun i ↦ e2 (W ω i))) =
        g ∘ (fun ω ↦
          (maskRV V (Finset.univ.filter fun i ↦ w₀ i = 1) ω,
           maskRV Vb (Finset.univ.filter fun i ↦ w₀ i = 0) ω, W ω)) := by
      ext ω : 1
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
      · by_cases hi : w₀ i = 1 <;> simp [g, hi]
      · by_cases hi : w₀ i = 0 <;> simp [g, hi]
    symm at h0
    rw [hcomp, condEntropyBits_comp_inj_right p (e2 ∘ F) _ hg,
      condEntropyBits_comp_inj_left p F _ he2] at h0
    exact h0

/-- "If" direction of Lemma (`Section 4.6`, line 1072): existence of a `K × L` periodic tiling
by `D` (`2 ≤ K ≤ m`, `2 ≤ L ≤ n`) implies `predTtori' D m n`. -/
theorem predTtori'_sat {D : TilingSystem} {m n : ℕ}
    (h : ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ m ∧ 2 ≤ L ∧ L ≤ n ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles, IsPeriodicTiling D grid) :
    predTtori' D m n := by
  obtain ⟨K, L, hK, hKm, hL, hLn, grid, hper⟩ := h
  obtain ⟨Ω, hF, p, B, X₁, X₂, Y₁, Y₂, Z, F, W, V, Vb,
    hcB, hcX1, hcX2, hcY1, hcY2, hcZ, hcWVVb, hcF, hBody, _⟩ :=
    predTtori'_sat_at hK hL grid hper
  rw [predTtori'_def]
  exact ⟨Ω, hF, p, B, X₁, X₂, Y₁, Y₂, Z, F, W, V, Vb,
    hcB, hcX1 ▸ hKm, hcX2 ▸ hKm, hcY1 ▸ hLn, hcY2 ▸ hLn, hcZ.le, hcWVVb, hcF.le, hBody⟩

/-- Full semantic equivalence for $\mathrm{Ttori}'_{\mathcal{D}}$ (`Section 4.6`, line 1072):
`predTtori' D m n` holds iff `D` admits a periodic tiling of size `K × L` with `2 ≤ K ≤ m` and
`2 ≤ L ≤ n`. -/
theorem predTtori'_iff (D : TilingSystem) (m n : ℕ) :
    predTtori' D m n ↔
      ∃ (K L : ℕ), 2 ≤ K ∧ K ≤ m ∧ 2 ≤ L ∧ L ≤ n ∧
        ∃ grid : Fin K → Fin L → Fin D.numTiles, IsPeriodicTiling D grid :=
  ⟨predTtori'_only_if, predTtori'_sat⟩

end TorusLift

end Papers.arxiv_2408_02550
