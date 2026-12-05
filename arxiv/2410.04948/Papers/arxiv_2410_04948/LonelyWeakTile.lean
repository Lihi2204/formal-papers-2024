module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v1, https://arxiv.org/abs/2410.04948v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2410_04948.FourierZeros
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2410_04948.CyclotomicLinearIndependence

/-!
# Non-Spectrality of $P_t$ and the Finite-Group Lonely Weak Tile

This module formalizes Section 3 (`main.tex:346–396`) of Kiss, Londner, Matolcsi, and Somlai,
*A lonely weak tile* (`arXiv:2410.04948`):

1. **Non-Orthogonality Graph $\Gamma$** (`main.tex:362–364`):
   - `nonOrthogGraph` on $H = \mathbb{Z}_p^4$, joining distinct frequencies $\rho_1 \ne \rho_2$
     whenever $\hat{1}_B(\rho_1 - \rho_2) \ne 0$.
   - `ncard_le_two_mul_of_isIndepSet_nonOrthogGraph`: every independent set in `nonOrthogGraph`
     corresponds to pairwise orthogonal characters on $B$ and hence has cardinality at most
     $|B| = 2p$.
2. **Non-Spectrality of $P_t$** (Lemma 3.5, `main.tex:348–396`):
   - `not_isSpectral_lonelySet`: for primes $p > 3$ and $q > 6p^4$ and any basis
     $v_1, v_2, v_3, v_4$ of $\mathbb{Z}_p^4$, the shifted product $P_t \subseteq E = G \times H$
     is not spectral.
3. **Finite-Group Lonely Weak Tile Theorems**:
   - `lonelyWeakTile_finite`: $P_t$ pd-tiles $E$, weakly tiles its complement $P_t^c$, does not
     tile $E$ by translations, and is not spectral.
   - `exists_lonelyWeakTile_finite`: explicit non-vacuity instantiation in $E = G \times H$ for
     $p = 5$, $q = 3761$, and the standard basis of $\mathbb{Z}_5^4$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_04948

/-! ### 1. Conjugate Symmetry and the Non-Orthogonality Graph $\Gamma$ -/

private theorem stdAddChar_neg_eq_star {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [stdAddChar_eq_pow_val, norm_pow, stdAddChar_one_eq_exp]
    have hre : (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hre, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmul1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hmul2 : ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

private theorem fourierTransform_setIndicator_charH_neg {p : ℕ} [NeZero p]
    (B : Set (GroupH p)) (ρ : GroupH p) :
    fourierTransform (setIndicator B) (charH p (-ρ)) =
      starRingEnd ℂ (fourierTransform (setIndicator B) (charH p ρ)) := by
  classical
  rw [fourierTransform_setIndicator_apply, fourierTransform_setIndicator_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [charH_apply, charH_apply, neg_dotProduct, stdAddChar_neg_eq_star]

/-- The non-orthogonality graph on $\hat{H} \cong \mathbb{Z}_p^4$ joining distinct frequencies
$\rho_1 \ne \rho_2$ whenever $\hat{1}_B(\rho_1 - \rho_2) \ne 0$. -/
def nonOrthogGraph (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : SimpleGraph (GroupH p) where
  Adj ρ₁ ρ₂ :=
    ρ₁ ≠ ρ₂ ∧
      fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p (ρ₁ - ρ₂)) ≠ 0
  symm := ⟨fun ρ₁ ρ₂ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hneg : ρ₂ - ρ₁ = -(ρ₁ - ρ₂) := by abel
    rw [hneg, fourierTransform_setIndicator_charH_neg]
    exact map_ne_zero (starRingEnd ℂ) |>.mpr h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem nonOrthogGraph_adj_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ρ₁ ρ₂ : GroupH p) :
    (nonOrthogGraph p hp2).Adj ρ₁ ρ₂ ↔
      ρ₁ ≠ ρ₂ ∧
        fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p (ρ₁ - ρ₂)) ≠ 0 := by
  rfl

/-- Any independent set in `nonOrthogGraph` maps to pairwise orthogonal characters on $B$ and
therefore has cardinality at most $|B| = 2p$. -/
theorem ncard_le_two_mul_of_isIndepSet_nonOrthogGraph {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {I : Set (GroupH p)}
    (hI : ∀ ρ₁ ∈ I, ∀ ρ₂ ∈ I, ¬ (nonOrthogGraph p hp2).Adj ρ₁ ρ₂) :
    I.ncard ≤ 2 * p := by
  have horth : IsPairwiseOrthogonalOn (fergusonSothanaphanB p hp2) (charH p '' I) := by
    rw [isPairwiseOrthogonalOn_iff]
    rintro _ ⟨ρ₁, hρ₁, rfl⟩ _ ⟨ρ₂, hρ₂, rfl⟩ hne
    have hρne : ρ₁ ≠ ρ₂ := fun hEq ↦ hne (congrArg (charH p) hEq)
    have hnotAdj := hI ρ₁ hρ₁ ρ₂ hρ₂
    rw [nonOrthogGraph_adj_iff] at hnotAdj
    have hzero :
        fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p (ρ₁ - ρ₂)) = 0 := by
      by_contra hnz
      exact hnotAdj ⟨hρne, hnz⟩
    rwa [charH_sub] at hzero
  have hle := horth.ncard_le (fergusonSothanaphanB_nonempty p hp2)
  rw [Set.ncard_image_of_injective I (charH_injective p), ncard_fergusonSothanaphanB p hp2] at hle
  exact hle

/-! ### 2. Non-Spectrality of $P_t$ -/

/-- For primes $p > 3$ and $q > 6p^4$ and any basis $v$ of $\mathbb{Z}_p^4$, the shifted product
set $P_t \subseteq E = G \times H$ is not spectral. -/
theorem not_isSpectral_lonelySet {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    ¬ IsSpectral (lonelySet p q (by omega) v) := by
  classical
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by
    have : 0 < 6 * p ^ 4 := by positivity
    omega
  have hq120 : 120 ≤ q := by
    have hp4 : 4 ≤ p := by omega
    have hpow : 4 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp4 4
    omega
  rw [isSpectral_iff]
  rintro ⟨S, hS⟩
  rw [isSpectrum_iff] at hS
  rcases hS with ⟨_, hScard, hSorth⟩
  rw [ncard_lonelySet] at hScard
  rw [isPairwiseOrthogonalOn_iff] at hSorth
  let T : Finset (GroupE p q) := Finset.univ.filter fun x : GroupE p q ↦ charE p q x.1 x.2 ∈ S
  have hT_card : T.card = 6 ^ 4 * q * (2 * p) := by
    rw [← hScard, Set.ncard_eq_toFinset_card' S]
    refine (Finset.card_bij (fun χ _ ↦ (charEEquiv p q).symm χ) ?_ ?_ ?_).symm
    · intro χ hχ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have happly : charE p q ((charEEquiv p q).symm χ).1 ((charEEquiv p q).symm χ).2 = χ := by
        rw [← charEEquiv_apply]
        exact (charEEquiv p q).apply_symm_apply χ
      rw [happly]
      exact Set.mem_toFinset.mp hχ
    · intro χ₁ _ χ₂ _ h
      exact (charEEquiv p q).symm.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨charE p q x.1 x.2, Set.mem_toFinset.mpr hx.2, ?_⟩
      rw [← charEEquiv_apply]
      exact (charEEquiv p q).symm_apply_apply x
  have hT_orth : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      fourierTransform (setIndicator (lonelySet p q (by omega) v))
        (charE p q (x.1 - y.1) (x.2 - y.2)) = 0 := by
    intro x hx y hy hxy
    have hxS : charE p q x.1 x.2 ∈ S := (Finset.mem_filter.mp hx).2
    have hyS : charE p q y.1 y.2 ∈ S := (Finset.mem_filter.mp hy).2
    have hne : charE p q x.1 x.2 ≠ charE p q y.1 y.2 := fun hEq ↦
      hxy (charE_injective p q hEq)
    have horth := hSorth hxS hyS hne
    dsimp only at horth
    rwa [← charE_sub] at horth
  let V : Finset (GroupH p) := T.image Prod.snd
  let fiber : GroupH p → Finset (GroupG q) := fun ρ ↦
    Finset.univ.filter fun γ : GroupG q ↦ (γ, ρ) ∈ T
  let Y : Finset (GroupH p) :=
    V.filter fun ρ ↦ ∀ ρ' ∈ V, ¬ (nonOrthogGraph p (by omega)).Adj ρ ρ'
  have hT_sum : T.card = ∑ ρ ∈ V, (fiber ρ).card := by
    have hpart : T.card = ∑ ρ ∈ V, (T.filter fun x : GroupE p q ↦ x.2 = ρ).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image_of_mem Prod.snd hx
    rw [hpart]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases x with ⟨γ, ρ'⟩
      dsimp only at hx ⊢
      rw [← hx.2]
      exact hx.1
    · intro x hx y hy hEq
      rw [Finset.mem_filter] at hx hy
      exact Prod.ext hEq (hx.2.trans hy.2.symm)
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      exact ⟨(γ, ρ), Finset.mem_filter.mpr ⟨hγ.2, rfl⟩, rfl⟩
  have hY_sub : Y ⊆ V := Finset.filter_subset _ _
  have hY_card : Y.card ≤ 2 * p := by
    rw [← Set.ncard_coe_finset]
    refine ncard_le_two_mul_of_isIndepSet_nonOrthogGraph (hp2 := by omega) ?_
    intro ρ₁ hρ₁ ρ₂ hρ₂
    have hρ₁' := Finset.mem_filter.mp hρ₁
    have hρ₂V : ρ₂ ∈ V := hY_sub hρ₂
    exact hρ₁'.2 ρ₂ hρ₂V
  have hfiber_le (ρ : GroupH p) : (fiber ρ).card ≤ 6 ^ 4 * q - 1 := by
    let Sρ : Set (AddChar (GroupG q) ℂ) :=
      (fun γ : GroupG q ↦ charG q γ.1 γ.2) '' (fiber ρ : Set (GroupG q))
    have hSρ_orth : IsPairwiseOrthogonalOn (kolountzakisMatolcsiA q) Sρ := by
      rw [isPairwiseOrthogonalOn_iff]
      rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ hne
      have hγT : (γ, ρ) ∈ T := (Finset.mem_filter.mp hγ).2
      have hγ'T : (γ', ρ) ∈ T := (Finset.mem_filter.mp hγ').2
      have hne_pair : (γ, ρ) ≠ (γ', ρ) := fun hEq ↦
        hne (by rw [(Prod.mk.inj hEq).1])
      have horth := hT_orth (γ, ρ) hγT (γ', ρ) hγ'T hne_pair
      dsimp only at horth
      rw [sub_self] at horth
      have hrho0 := fourierTransform_lonelySet_rho_zero (p := p) (q := q) (by omega) v
        (γ - γ').1 (γ - γ').2
      rw [hrho0] at horth
      have h2p : (2 * p : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : 2 * p ≠ 0)
      have hA0 :
          fourierTransform (setIndicator (kolountzakisMatolcsiA q))
            (charG q (γ - γ').1 (γ - γ').2) = 0 :=
        (mul_eq_zero.mp horth).resolve_left h2p
      rwa [Prod.fst_sub, Prod.snd_sub, charG_sub] at hA0
    have hle := ncard_le_of_isPairwiseOrthogonalOn_kolountzakisMatolcsiA hq120 hSρ_orth
    rw [Set.ncard_image_of_injective _ (charG_injective q), Set.ncard_coe_finset] at hle
    exact hle
  have hnoniso_le : ∀ ρ ∈ V \ Y, (fiber ρ).card ≤ 6 ^ 5 := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    rcases hρ with ⟨hρV, hρnotY⟩
    have hexAdj : ∃ ρ₁ ∈ V, (nonOrthogGraph p (by omega)).Adj ρ ρ₁ := by
      by_contra hall
      push Not at hall
      exact hρnotY (Finset.mem_filter.mpr ⟨hρV, hall⟩)
    obtain ⟨ρ₁, hρ₁V, hadj⟩ := hexAdj
    have hadj' : (nonOrthogGraph p (by omega)).Adj ρ₁ ρ := hadj.symm
    rw [nonOrthogGraph_adj_iff] at hadj'
    rcases hadj' with ⟨hρ₁_ne, hB_ne⟩
    rcases Finset.mem_image.mp hρ₁V with ⟨⟨⟨γ₁, γ₂⟩, ρ₁'⟩, hmem1, hEq1⟩
    dsimp only at hEq1
    subst hEq1
    have hsub_slice : fiber ρ ⊆ Finset.univ.image (fun u₁ : GroupG1 ↦ (u₁, γ₂)) := by
      intro ⟨γ₁', γ₂'⟩ hγ'
      have hmem' : ((γ₁', γ₂'), ρ) ∈ T := (Finset.mem_filter.mp hγ').2
      have hne_pair : ((γ₁, γ₂), ρ₁') ≠ ((γ₁', γ₂'), ρ) := fun hEq ↦
        hρ₁_ne (Prod.mk.inj hEq).2
      have horth := hT_orth ((γ₁, γ₂), ρ₁') hmem1 ((γ₁', γ₂'), ρ) hmem' hne_pair
      dsimp only at horth
      have hγ₂_eq : γ₂' = γ₂ := by
        by_contra hne2
        have hsub2 : γ₂ - γ₂' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne2)
        have hsubρ : ρ₁' - ρ ≠ 0 := sub_ne_zero.mpr hρ₁_ne
        exact fourierTransform_lonelySet_ne_zero hp3 hq v hB_ne hsubρ hsub2 horth
      subst hγ₂_eq
      exact Finset.mem_image.mpr ⟨γ₁', Finset.mem_univ γ₁', rfl⟩
    calc
      (fiber ρ).card ≤ (Finset.univ.image (fun u₁ : GroupG1 ↦ (u₁, γ₂))).card :=
        Finset.card_le_card hsub_slice
      _ ≤ (Finset.univ : Finset GroupG1).card := Finset.card_image_le
      _ = 6 ^ 5 := by simp
  by_cases hV_le : V.card ≤ 2 * p
  · have hbound : T.card ≤ 2 * p * (6 ^ 4 * q - 1) := by
      calc
        T.card = ∑ ρ ∈ V, (fiber ρ).card := hT_sum
        _ ≤ ∑ _ρ ∈ V, (6 ^ 4 * q - 1) := Finset.sum_le_sum fun ρ _ ↦ hfiber_le ρ
        _ = V.card * (6 ^ 4 * q - 1) := by simp
        _ ≤ 2 * p * (6 ^ 4 * q - 1) := Nat.mul_le_mul_right _ hV_le
    have hlt : 2 * p * (6 ^ 4 * q - 1) < 6 ^ 4 * q * (2 * p) := by
      have h1 : 1 ≤ 6 ^ 4 * q := by nlinarith
      have h2 : 2 * p * (6 ^ 4 * q - 1) + 2 * p = 6 ^ 4 * q * (2 * p) := by
        have hmul : 2 * p * (6 ^ 4 * q - 1 + 1) = 2 * p * (6 ^ 4 * q) := by
          rw [Nat.sub_add_cancel h1]
        linarith
      omega
    omega
  · by_cases hY_lt : Y.card < 2 * p
    · have hsplit :
          ∑ ρ ∈ V, (fiber ρ).card =
            (∑ ρ ∈ Y, (fiber ρ).card) + ∑ ρ ∈ V \ Y, (fiber ρ).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hY_sub]
      have hV_sdiff_le : (V \ Y).card ≤ p ^ 4 := by
        calc
          (V \ Y).card ≤ (Finset.univ : Finset (GroupH p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = p ^ 4 := by simp
      have hsumY : ∑ ρ ∈ Y, (fiber ρ).card ≤ (2 * p - 1) * (6 ^ 4 * q - 1) := by
        calc
          ∑ ρ ∈ Y, (fiber ρ).card ≤ ∑ _ρ ∈ Y, (6 ^ 4 * q - 1) :=
            Finset.sum_le_sum fun ρ _ ↦ hfiber_le ρ
          _ = Y.card * (6 ^ 4 * q - 1) := by simp
          _ ≤ (2 * p - 1) * (6 ^ 4 * q - 1) := Nat.mul_le_mul_right _ (by omega)
      have hsumRest : ∑ ρ ∈ V \ Y, (fiber ρ).card ≤ p ^ 4 * 6 ^ 5 := by
        calc
          ∑ ρ ∈ V \ Y, (fiber ρ).card ≤ ∑ _ρ ∈ V \ Y, 6 ^ 5 :=
            Finset.sum_le_sum fun ρ hρ ↦ hnoniso_le ρ hρ
          _ = (V \ Y).card * 6 ^ 5 := by simp
          _ ≤ p ^ 4 * 6 ^ 5 := Nat.mul_le_mul_right _ hV_sdiff_le
      have hbound : T.card ≤ (2 * p - 1) * (6 ^ 4 * q - 1) + p ^ 4 * 6 ^ 5 := by
        rw [hT_sum, hsplit]
        exact Nat.add_le_add hsumY hsumRest
      have hlt : (2 * p - 1) * (6 ^ 4 * q - 1) + p ^ 4 * 6 ^ 5 < 6 ^ 4 * q * (2 * p) := by
        have hstep1 : (2 * p - 1) * (6 ^ 4 * q - 1) ≤ (2 * p - 1) * (6 ^ 4 * q) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hstep2 : p ^ 4 * 6 ^ 5 < 6 ^ 4 * q := by
          have h65 : p ^ 4 * 6 ^ 5 = 6 ^ 4 * (6 * p ^ 4) := by ring
          rw [h65]
          exact Nat.mul_lt_mul_of_pos_left hq (by positivity)
        have hstep3 : (2 * p - 1) * (6 ^ 4 * q) + 6 ^ 4 * q = 6 ^ 4 * q * (2 * p) := by
          have h2p1 : 2 * p - 1 + 1 = 2 * p := by omega
          calc
            (2 * p - 1) * (6 ^ 4 * q) + 6 ^ 4 * q = (2 * p - 1 + 1) * (6 ^ 4 * q) := by ring
            _ = 2 * p * (6 ^ 4 * q) := by rw [h2p1]
            _ = 6 ^ 4 * q * (2 * p) := mul_comm _ _
        omega
      omega
    · have hY_eq : Y.card = 2 * p := by omega
      have hlt_V : Y.card < V.card := by omega
      have hne_sdiff : (V \ Y).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨w, hw⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at hw
      rcases hw with ⟨hwV, hwnotY⟩
      have hindep :
          ∀ ρ₁ ∈ (insert w Y : Set (GroupH p)), ∀ ρ₂ ∈ (insert w Y : Set (GroupH p)),
            ¬ (nonOrthogGraph p (by omega)).Adj ρ₁ ρ₂ := by
        intro ρ₁ hρ₁ ρ₂ hρ₂
        rcases Set.mem_insert_iff.mp hρ₁ with hρ₁w | hρ₁Y
        · rw [hρ₁w]
          rcases Set.mem_insert_iff.mp hρ₂ with hρ₂w | hρ₂Y
          · rw [hρ₂w]
            exact (nonOrthogGraph p (by omega)).loopless.irrefl w
          · intro hadj
            exact (Finset.mem_filter.mp hρ₂Y).2 w hwV hadj.symm
        · rcases Set.mem_insert_iff.mp hρ₂ with hρ₂w | hρ₂Y
          · rw [hρ₂w]
            exact (Finset.mem_filter.mp hρ₁Y).2 w hwV
          · exact (Finset.mem_filter.mp hρ₁Y).2 ρ₂ (hY_sub hρ₂Y)
      have hcard_le := ncard_le_two_mul_of_isIndepSet_nonOrthogGraph (hp2 := by omega) hindep
      have hcard_eq : (insert w Y : Set (GroupH p)).ncard = 2 * p + 1 := by
        have hnotmem : w ∉ (Y : Set (GroupH p)) := hwnotY
        rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _), Set.ncard_coe_finset, hY_eq]
      omega

/-! ### 3. Finite-Group Lonely Weak Tile Theorems -/

/-- Main finite-group construction: for primes $p > 3$ and $q > 6p^4$ and any basis $v$ of
$\mathbb{Z}_p^4$, the shifted product $P_t \subseteq E = (\mathbb{Z}_6^5 \times \mathbb{Z}_q)
\times \mathbb{Z}_p^4$ is a lonely weak tile (it pd-tiles $E$ and weakly tiles its complement,
yet neither tiles $E$ by translations nor is spectral). -/
theorem lonelyWeakTile_finite {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) :
    PdTilesWeakly (lonelySet p q (by omega) v) ∧
      WeaklyTilesComplement (lonelySet p q (by omega) v) ∧
      ¬ IsTile (lonelySet p q (by omega) v) ∧
      ¬ IsSpectral (lonelySet p q (by omega) v) :=
  ⟨pdTilesWeakly_lonelySet p q (by omega) v,
    weaklyTilesComplement_lonelySet p q (by omega) v,
    not_isTile_lonelySet p q (by omega) v,
    not_isSpectral_lonelySet hp3 hq v⟩

/-- Concrete non-vacuity instantiation of the finite-group lonely weak tile in
$E = (\mathbb{Z}_6^5 \times \mathbb{Z}_{3761}) \times \mathbb{Z}_5^4$. -/
theorem exists_lonelyWeakTile_finite :
    ∃ X : Set (GroupE 5 3761),
      X.Nonempty ∧ PdTilesWeakly X ∧ WeaklyTilesComplement X ∧ ¬ IsTile X ∧ ¬ IsSpectral X := by
  have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hq : Fact (Nat.Prime 3761) := ⟨by norm_num⟩
  let v : Module.Basis (Fin 4) (ZMod 5) (GroupH 5) := Pi.basisFun (ZMod 5) (Fin 4)
  refine ⟨lonelySet 5 3761 (by decide) v, nonempty_lonelySet 5 3761 (by decide) v, ?_⟩
  exact lonelyWeakTile_finite (p := 5) (q := 3761) (by decide) (by norm_num) v

end Papers.arxiv_2410_04948
