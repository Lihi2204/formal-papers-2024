module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.ParameterClosure

import Mathlib.Tactic.Positivity

/-!
# Minimum Color-Class Size on Partitions, `k`-ESS-Sigma Transfer, and Rainbow Sigma

Formalization of Section 2 Theorem 2.2 (`k`-ESS-sigma transfer and partition minimum color-class
size $\sigma(\mathcal{A}, \mathcal{F})$) and the Section 3 rainbow Turán abstract chromatic number
and $\sigma$ computation of Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya,
*On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 179–198 and 285–295), proved under standard Lean
axioms.

## Main declarations

- **Family and partition minimum color-class size (`Papers.«arxiv-2410.09617»`)**: `familySigma`,
  `familySigma_def`, `GraphPartition.sigma`, `GraphPartition.sigma_def`,
  `GraphPartition.exists_forbidden_completeMultipartite_of_isSuitableAt`,
  `GraphPartition.IsMonotone.not_colorable_pred_of_forbidden`,
  `GraphPartition.IsMonotone.sigma_eq_familySigma`.
- **Theorem 2.2 (`k`-ESS-sigma transfer)**: `GraphParameter.IsWeaklyESSSigma`,
  `GraphParameter.IsStronglyESSSigma`, `GraphParameter.IsWeaklyESSSigmaWrt`,
  `GraphParameter.IsStronglyESSSigmaWrt`, `GraphParameter.IsWeaklyESSSigma.two_le`,
  `GraphParameter.IsStronglyESSSigma.isWeaklyESSSigma`,
  `GraphParameter.IsStronglyESSSigmaWrt.isWeaklyESSSigmaWrt`,
  `GraphParameter.IsWeaklyESSSigma.wrt_of_allowed`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_allowed`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_sigma_eq_one`,
  `GraphParameter.IsWeaklyESSSigma.wrt_of_isMonotone_of_sigma_le_two`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_isMonotone_of_sigma_le_two`,
  `exists_counterexample_stronglyESSSigma_suitable`,
  `exists_counterexample_literal_line188_stronglyESSSigma`.
- **Section 3 rainbow Turán suitability, abstract chromatic number, and $\sigma$**:
  `isSuitableAt_rainbowPartition`, `isSuitable_rainbowPartition`,
  `abstractChromaticNumber_rainbowPartition`, `sigma_rainbowPartition`,
  `abstractChromaticNumber_rainbowPartition_top_fin_three`,
  `sigma_rainbowPartition_completeEquipartiteGraph_three_two`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 179, 186 ($\sigma(\mathcal{F})$ and $\sigma(\mathcal{A}, \mathcal{F})$): `familySigma`,
  `GraphPartition.sigma`, `GraphPartition.exists_forbidden_completeMultipartite_of_isSuitableAt`,
  `GraphPartition.IsMonotone.not_colorable_pred_of_forbidden`,
  `GraphPartition.IsMonotone.sigma_eq_familySigma`.
- Lines 181–198 (Theorem 2.2): `GraphParameter.IsWeaklyESSSigma`,
  `GraphParameter.IsStronglyESSSigma`, `GraphParameter.IsWeaklyESSSigmaWrt`,
  `GraphParameter.IsStronglyESSSigmaWrt`, `GraphParameter.IsWeaklyESSSigma.wrt_of_allowed`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_allowed`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_sigma_eq_one`,
  `GraphParameter.IsWeaklyESSSigma.wrt_of_isMonotone_of_sigma_le_two`,
  `GraphParameter.IsStronglyESSSigma.wrt_of_isMonotone_of_sigma_le_two`,
  `exists_counterexample_stronglyESSSigma_suitable`,
  `exists_counterexample_literal_line188_stronglyESSSigma`.
- Lines 285–295 (rainbow Turán abstract chromatic number and $\sigma$):
  `isSuitableAt_rainbowPartition`, `isSuitable_rainbowPartition`,
  `abstractChromaticNumber_rainbowPartition`, `sigma_rainbowPartition`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Finset SimpleGraph

/-! ### 1. Family and Partition Minimum Color-Class Size -/

section PartitionSigma

/-- For a graph class `ℱ` and integer `k`, `familySigma ℱ k` (`σ(ℱ)`) is the smallest minimum
color-class size `minColorClassCard F` among finite `k`-chromatic graphs `F` in `ℱ`. -/
@[expose]
noncomputable def familySigma (ℱ : GraphClass) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
    ℱ F ∧ F.chromaticNumber = (k : ℕ∞) ∧ m = minColorClassCard F}

lemma familySigma_def (ℱ : GraphClass) (k : ℕ) :
    familySigma ℱ k =
      sInf {m : ℕ | ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
        ℱ F ∧ F.chromaticNumber = (k : ℕ∞) ∧ m = minColorClassCard F} :=
  rfl

/-- For a `GraphPartition` `P` and integer `k`, `P.sigma k` (`σ(𝒜, ℱ)`) is the smallest minimum
color-class size `minColorClassCard T` among finite complete `k`-partite graphs `T` of chromatic
number `k` such that every finite graph in `P.allowed` is `T`-free. -/
@[expose]
noncomputable def GraphPartition.sigma (P : GraphPartition) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W),
    IsCompleteMultipartiteWithParts k T ∧ T.chromaticNumber = (k : ℕ∞) ∧
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → T.Free G) ∧
      m = minColorClassCard T}

lemma GraphPartition.sigma_def (P : GraphPartition) (k : ℕ) :
    P.sigma k =
      sInf {m : ℕ | ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W),
        IsCompleteMultipartiteWithParts k T ∧ T.chromaticNumber = (k : ℕ∞) ∧
          (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → T.Free G) ∧
          m = minColorClassCard T} :=
  rfl

private lemma chromaticNumber_turanGraph_of_le {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (turanGraph m k).chromaticNumber = (k : ℕ∞) := by
  have hnz : NeZero k := ⟨by omega⟩
  apply le_antisymm (Colorable.turanGraph m k).chromaticNumber_le
  have hhom : (⊤ : SimpleGraph (Fin k)) →g turanGraph m k :=
    ⟨Fin.castLEEmb hkm, fun {a b} hab ↦ by
      dsimp
      simp only [turanGraph_adj, Fin.val_castLE, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
      exact Fin.val_ne_of_ne hab⟩
  simpa using chromaticNumber_mono_of_hom hhom

private lemma nonempty_of_chromaticNumber_eq_coe {W : Type*} {F : SimpleGraph W} {k : ℕ}
    (hk : 1 ≤ k) (hχ : F.chromaticNumber = (k : ℕ∞)) : Nonempty W := by
  by_contra hne
  have : IsEmpty W := not_nonempty_iff.mp hne
  rw [chromaticNumber_eq_zero_of_isEmpty] at hχ
  norm_cast at hχ
  omega

private lemma minColorClassCard_mono_of_isContained {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} {k : ℕ} (hk : 1 ≤ k)
    (hsub : F₁ ⊑ F₂) (hχ₁ : F₁.chromaticNumber = (k : ℕ∞))
    (hχ₂ : F₂.chromaticNumber = (k : ℕ∞)) :
    minColorClassCard F₁ ≤ minColorClassCard F₂ := by
  obtain ⟨f⟩ := hsub
  have : Nonempty W₂ := nonempty_of_chromaticNumber_eq_coe hk hχ₂
  obtain ⟨C₂, hk₀, hC₂⟩ := exists_coloring_card_eq_minColorClassCard hχ₂
  have htoNat : F₁.chromaticNumber.toNat = k := by simp [hχ₁]
  let C₁ : F₁.Coloring (Fin F₁.chromaticNumber.toNat) :=
    F₁.recolorOfEquiv (finCongr htoNat.symm) (C₂.comap f.toHom)
  let c₀ : Fin F₁.chromaticNumber.toNat := finCongr htoNat.symm ⟨0, hk₀⟩
  have hsInf : minColorClassCard F₁ ≤ (Finset.univ.filter (fun w ↦ C₁ w = c₀)).card :=
    Nat.sInf_le ⟨C₁, c₀, rfl⟩
  refine hsInf.trans ?_
  rw [← hC₂]
  refine Finset.card_le_card_of_injOn f (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
  have hw' : C₁ w = c₀ := (Finset.mem_filter.mp hw).2
  have hCw : C₂ (f w) = ⟨0, hk₀⟩ := (finCongr htoNat.symm).injective hw'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCw⟩

private lemma completeEquipartiteGraph_isContained_of_minPart {r m : ℕ}
    {W : Type*} {G : SimpleGraph W} (h : IsCompleteMultipartiteWithMinPart r m G) :
    completeEquipartiteGraph r m ⊑ G := by
  obtain ⟨Vp, _, hcard, ⟨e⟩⟩ := h
  let ι : ∀ i : Fin r, Fin m ↪ Vp i := fun i ↦
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  have emb : completeEquipartiteGraph r m ↪g G :=
    e.symm.toEmbedding.comp
      { toFun := fun x ↦ ⟨x.1, ι x.1 x.2⟩
        inj' := fun (i₁, j₁) (i₂, j₂) heq ↦ by
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨rfl, hj⟩ := heq
          exact Prod.ext rfl ((ι i₁).injective (eq_of_heq hj))
        map_rel_iff' := Iff.rfl }
  exact emb.isIndContained.isContained

/-- If `P.IsSuitableAt k`, then `1 ≤ P.sigma k` and `P.sigma k` is attained by a finite complete
`k`-partite graph `F` in `P.forbidden` of chromatic number `k` that is free in every allowed
finite graph. -/
theorem GraphPartition.exists_forbidden_completeMultipartite_of_isSuitableAt
    {P : GraphPartition} {k : ℕ} (hSk : P.IsSuitableAt k) :
    1 ≤ P.sigma k ∧
      ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
        IsCompleteMultipartiteWithParts k F ∧
        F.chromaticNumber = (k : ℕ∞) ∧
        P.forbidden F ∧
        minColorClassCard F = P.sigma k ∧
        ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → F.Free G := by
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hSk.2.2
  let m : ℕ := max m₁ k
  have hne : {s : ℕ | ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W),
      IsCompleteMultipartiteWithParts k T ∧ T.chromaticNumber = (k : ℕ∞) ∧
        (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → T.Free G) ∧
        s = minColorClassCard T}.Nonempty :=
    ⟨minColorClassCard (turanGraph m k), Fin m, inferInstance, turanGraph m k,
      isCompleteMultipartiteWithParts_turanGraph m hSk.1,
      chromaticNumber_turanGraph_of_le hSk.1 (le_max_right m₁ k),
      fun _ _ G hG ↦ hm₁ m (le_max_left m₁ k) G hG, rfl⟩
  obtain ⟨W, hW, F, hF_cm, hF_chi, hF_free, hF_eq⟩ := Nat.sInf_mem hne
  rw [← GraphPartition.sigma_def] at hF_eq
  have : Nonempty W := nonempty_of_chromaticNumber_eq_coe hSk.1 hF_chi
  have hpos : 1 ≤ P.sigma k := hF_eq ▸ one_le_minColorClassCard F
  have hforb : P.forbidden F :=
    (P.forbidden_iff F).mpr fun hall ↦ hF_free F hall (.refl F)
  exact ⟨hpos, W, hW, F, hF_cm, hF_chi, hforb, hF_eq.symm, hF_free⟩

/-- If `P` is a monotone `GraphPartition` satisfying `P.IsSuitableAt k`, then no finite graph in
`P.forbidden` is `(k - 1)`-colorable (so `k` is the minimum chromatic number in `P.forbidden`). -/
theorem GraphPartition.IsMonotone.not_colorable_pred_of_forbidden {P : GraphPartition} {k : ℕ}
    (hMon : P.IsMonotone) (hSk : P.IsSuitableAt k) {W : Type} [Finite W] {F : SimpleGraph W}
    (hF : P.forbidden F) : ¬ F.Colorable (k - 1) := by
  have := Fintype.ofFinite W
  rintro ⟨C⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hSk.2.1
  let M : ℕ := max n₀ (Fintype.card W)
  have hsub : F ⊑ completeEquipartiteGraph (k - 1) M :=
    isContained_completeEquipartiteGraph_of_colorable C M fun c ↦
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (le_max_right n₀ _)
  have hall : P.allowed (completeEquipartiteGraph (k - 1) M) :=
    hn₀ M (le_max_left _ _) (completeEquipartiteGraph (k - 1) M)
      (isCompleteMultipartiteWithMinPart_completeEquipartiteGraph (k - 1) M)
  exact (P.forbidden_iff F).mp hF (hMon hsub hall)

/-- For any monotone `GraphPartition` `P` with `P.IsSuitableAt k`, the partition invariant
`P.sigma k` coincides with the family invariant `familySigma P.forbidden k`. -/
theorem GraphPartition.IsMonotone.sigma_eq_familySigma {P : GraphPartition} {k : ℕ}
    (hMon : P.IsMonotone) (hSk : P.IsSuitableAt k) :
    P.sigma k = familySigma P.forbidden k := by
  obtain ⟨_, W₀, _, F₀, _, hF₀_chi, hF₀_forb, hF₀_sig, _⟩ :=
    P.exists_forbidden_completeMultipartite_of_isSuitableAt hSk
  have hfam_le : familySigma P.forbidden k ≤ P.sigma k := by
    rw [familySigma_def, ← hF₀_sig]
    exact Nat.sInf_le ⟨W₀, inferInstance, F₀, hF₀_forb, hF₀_chi, rfl⟩
  refine le_antisymm ?_ hfam_le
  rw [familySigma_def]
  refine le_csInf ⟨minColorClassCard F₀, W₀, inferInstance, F₀, hF₀_forb, hF₀_chi, rfl⟩ ?_
  rintro _ ⟨W, _, F, hF_forb, hF_chi, rfl⟩
  have : Nonempty W := nonempty_of_chromaticNumber_eq_coe hSk.1 hF_chi
  let s : ℕ := minColorClassCard F
  have hs : 1 ≤ s := one_le_minColorClassCard F
  let n : ℕ := max s (Fintype.card W)
  have hn_pos : 1 ≤ n := hs.trans (le_max_left _ _)
  let U := unbalancedMultipartiteGraph k s n
  have hFU : F ⊑ U := isContained_unbalancedMultipartiteGraph hF_chi le_rfl (le_max_right _ _)
  have hU_cm : IsCompleteMultipartiteWithParts k U :=
    ⟨fun i ↦ Fin (if i.1 = 0 then s else n), fun _ ↦ inferInstance, ⟨Iso.refl⟩⟩
  have hU_chi : U.chromaticNumber = (k : ℕ∞) :=
    chromaticNumber_unbalancedMultipartiteGraph hs (Or.inr hn_pos)
  have hU_sig : minColorClassCard U = s :=
    minColorClassCard_unbalancedMultipartiteGraph hSk.1 hs (le_max_left _ _)
  have hU_free : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → U.Free G :=
    fun _ _ _ hG hUG ↦ (P.forbidden_iff F).mp hF_forb (hMon (hFU.trans hUG) hG)
  change P.sigma k ≤ s
  rw [GraphPartition.sigma_def, ← hU_sig]
  exact Nat.sInf_le ⟨_, inferInstance, U, hU_cm, hU_chi, hU_free, rfl⟩

end PartitionSigma

/-! ### 2. Weakly and Strongly `k`-ESS-Sigma Transfer and Theorem 2.2 Discrepancies -/

section SigmaTransfer

/-- A graph parameter `h` is **weakly `k`-ESS-sigma** if for every finite `k`-chromatic graph `F`,
there is a sequence of graphs `T n` on `Fin n` such that eventually `T n` is obtained from a
complete `(k - 1)`-partite graph by adding `minColorClassCard F - 1` universal vertices and
`turanTypeFun h n F = h (T n)`. -/
@[expose]
def GraphParameter.IsWeaklyESSSigma (h : GraphParameter) (k : ℕ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop,
        IsApexMultipartiteWithParts (k - 1) (minColorClassCard F - 1) (T n)) ∧
      (∀ᶠ n in atTop, turanTypeFun h n F = h (T n))

lemma GraphParameter.isWeaklyESSSigma_def (h : GraphParameter) (k : ℕ) :
    h.IsWeaklyESSSigma k ↔
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        ∃ T : ∀ n, SimpleGraph (Fin n),
          (∀ᶠ n in atTop,
            IsApexMultipartiteWithParts (k - 1) (minColorClassCard F - 1) (T n)) ∧
          (∀ᶠ n in atTop, turanTypeFun h n F = h (T n)) :=
  Iff.rfl

/-- A graph parameter `h` is **strongly `k`-ESS-sigma** if for every finite `k`-chromatic graph
`F`, eventually `turanTypeFun h n F = h (apexTuranGraph n (k - 1) (minColorClassCard F - 1))`. -/
@[expose]
def GraphParameter.IsStronglyESSSigma (h : GraphParameter) (k : ℕ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∀ᶠ n in atTop,
      turanTypeFun h n F = h (apexTuranGraph n (k - 1) (minColorClassCard F - 1))

lemma GraphParameter.isStronglyESSSigma_def (h : GraphParameter) (k : ℕ) :
    h.IsStronglyESSSigma k ↔
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        ∀ᶠ n in atTop,
          turanTypeFun h n F = h (apexTuranGraph n (k - 1) (minColorClassCard F - 1)) :=
  Iff.rfl

/-- A graph parameter `h` is **weakly `k`-ESS-sigma with respect to `P`** if there is a sequence
of graphs `T n` on `Fin n` such that eventually `T n` satisfies
`IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1) (T n)` and
`partitionTuranFun h n P = h (T n)`. -/
@[expose]
def GraphParameter.IsWeaklyESSSigmaWrt (h : GraphParameter) (k : ℕ)
    (P : GraphPartition) : Prop :=
  ∃ T : ∀ n, SimpleGraph (Fin n),
    (∀ᶠ n in atTop, IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1) (T n)) ∧
    (∀ᶠ n in atTop, partitionTuranFun h n P = h (T n))

lemma GraphParameter.isWeaklyESSSigmaWrt_def (h : GraphParameter) (k : ℕ)
    (P : GraphPartition) :
    h.IsWeaklyESSSigmaWrt k P ↔
      ∃ T : ∀ n, SimpleGraph (Fin n),
        (∀ᶠ n in atTop, IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1) (T n)) ∧
        (∀ᶠ n in atTop, partitionTuranFun h n P = h (T n)) := by rfl

/-- A graph parameter `h` is **strongly `k`-ESS-sigma with respect to `P`** if eventually
`partitionTuranFun h n P = h (apexTuranGraph n (k - 1) (P.sigma k - 1))`. -/
@[expose]
def GraphParameter.IsStronglyESSSigmaWrt (h : GraphParameter) (k : ℕ)
    (P : GraphPartition) : Prop :=
  ∀ᶠ n in atTop,
    partitionTuranFun h n P = h (apexTuranGraph n (k - 1) (P.sigma k - 1))

lemma GraphParameter.isStronglyESSSigmaWrt_def (h : GraphParameter) (k : ℕ)
    (P : GraphPartition) :
    h.IsStronglyESSSigmaWrt k P ↔
      ∀ᶠ n in atTop,
        partitionTuranFun h n P = h (apexTuranGraph n (k - 1) (P.sigma k - 1)) := by rfl

/-- Every weakly `k`-ESS-sigma property forces `2 ≤ k`. -/
theorem GraphParameter.IsWeaklyESSSigma.two_le {h : GraphParameter} {k : ℕ}
    (hSig : h.IsWeaklyESSSigma k) : 2 ≤ k := by
  by_contra! hk
  have hex : ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
      F.chromaticNumber = (k : ℕ∞) ∧ minColorClassCard F - 1 = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl
    · exact ⟨Empty, inferInstance, ⊥, by simp, by simp⟩
    · refine ⟨Fin 1, inferInstance, ⊥, by simp [chromaticNumber_bot], ?_⟩
      have hle := minColorClassCard_mul_chromaticNumber_le (⊥ : SimpleGraph (Fin 1))
      simp only [chromaticNumber_bot, ENat.toNat_one, mul_one, Fintype.card_fin] at hle
      omega
  obtain ⟨W, _, F, hF, hsub0⟩ := hex
  obtain ⟨T, hT, _⟩ := hSig F hF
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hT
  have h0 := hn₀ (max n₀ 1) (le_max_left _ _)
  rw [show k - 1 = 0 by omega, hsub0] at h0
  obtain ⟨S, hScard, _, V, _, ⟨iso⟩⟩ := h0
  have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
  let x₀ : (Sᶜ : Set (Fin (max n₀ 1))) := ⟨⟨0, by omega⟩, by simp [hSempty]⟩
  exact (iso x₀).1.elim0

/-- For `2 ≤ k`, every strongly `k`-ESS-sigma parameter is weakly `k`-ESS-sigma. -/
theorem GraphParameter.IsStronglyESSSigma.isWeaklyESSSigma {h : GraphParameter} {k : ℕ}
    (hk : 2 ≤ k) (hSig : h.IsStronglyESSSigma k) : h.IsWeaklyESSSigma k := by
  intro W _ F hF
  refine ⟨fun n ↦ apexTuranGraph n (k - 1) (minColorClassCard F - 1), ?_, hSig F hF⟩
  exact (eventually_ge_atTop (minColorClassCard F - 1)).mono fun n hn ↦
    isApexMultipartiteWithParts_apexTuranGraph hn (Or.inl (by omega))

/-- For `2 ≤ k`, every parameter that is strongly `k`-ESS-sigma with respect to `P` is also weakly
`k`-ESS-sigma with respect to `P`. -/
theorem GraphParameter.IsStronglyESSSigmaWrt.isWeaklyESSSigmaWrt {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hk : 2 ≤ k) (hSig : h.IsStronglyESSSigmaWrt k P) :
    h.IsWeaklyESSSigmaWrt k P :=
  ⟨fun n ↦ apexTuranGraph n (k - 1) (P.sigma k - 1),
    (eventually_ge_atTop (P.sigma k - 1)).mono fun _ hn ↦
      isApexMultipartiteWithParts_apexTuranGraph hn (Or.inl (by omega)),
    hSig⟩

/-- **Theorem 2.2 (repaired weak case)**: if `h` is weakly `k`-ESS-sigma, `P` is a suitable
`GraphPartition` with abstract chromatic number `k`, and graphs satisfying
`IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1)` are eventually allowed in `P`, then `h` is
weakly `k`-ESS-sigma with respect to `P`. -/
theorem GraphParameter.IsWeaklyESSSigma.wrt_of_allowed {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hSig : h.IsWeaklyESSSigma k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hall : ∀ᶠ n in atTop, ∀ (T : SimpleGraph (Fin n)),
      IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1) T → P.allowed T) :
    h.IsWeaklyESSSigmaWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨_, _, _, F, _, hF_chi, _, hF_sig, hF_free⟩ :=
    P.exists_forbidden_completeMultipartite_of_isSuitableAt hSk
  obtain ⟨T, hT_apex, hT_eq⟩ := hSig F hF_chi
  rw [hF_sig] at hT_apex
  refine ⟨T, hT_apex, ?_⟩
  filter_upwards [hall, hT_apex, hT_eq] with n hn_all hn_apex hn_eq
  have hTn_all : P.allowed (T n) := hn_all (T n) hn_apex
  refine le_antisymm ?_ (le_partitionTuranFun h hTn_all)
  rw [partitionTuranFun_def, ← hn_eq]
  refine csSup_le ⟨h (T n), T n, hTn_all, rfl⟩ ?_
  rintro _ ⟨G, hGP, rfl⟩
  exact le_turanTypeFun h (hF_free G hGP)

/-- **Theorem 2.2 (repaired strong case)**: if `h` is strongly `k`-ESS-sigma, `P` is a suitable
`GraphPartition` with abstract chromatic number `k`, and `apexTuranGraph n (k - 1) (P.sigma k - 1)`
is eventually allowed in `P`, then `h` is strongly `k`-ESS-sigma with respect to `P`. -/
theorem GraphParameter.IsStronglyESSSigma.wrt_of_allowed {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hSig : h.IsStronglyESSSigma k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hall : ∀ᶠ n in atTop, P.allowed (apexTuranGraph n (k - 1) (P.sigma k - 1))) :
    h.IsStronglyESSSigmaWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨_, _, _, F, _, hF_chi, _, hF_sig, hF_free⟩ :=
    P.exists_forbidden_completeMultipartite_of_isSuitableAt hSk
  have hF_eq := hSig F hF_chi
  rw [hF_sig] at hF_eq
  filter_upwards [hall, hF_eq] with n hn_all hn_eq
  refine le_antisymm ?_ (le_partitionTuranFun h hn_all)
  rw [partitionTuranFun_def, ← hn_eq]
  refine csSup_le ⟨h _, _, hn_all, rfl⟩ ?_
  rintro _ ⟨G, hGP, rfl⟩
  exact le_turanTypeFun h (hF_free G hGP)

/-- **Theorem 2.2 (unconditional strong transfer when `P.sigma k = 1`)**: if `2 ≤ k`, `h` is
strongly `k`-ESS-sigma, and `P` is any suitable `GraphPartition` with abstract chromatic number `k`
and `P.sigma k = 1`, then `h` is strongly `k`-ESS-sigma with respect to `P`. -/
theorem GraphParameter.IsStronglyESSSigma.wrt_of_sigma_eq_one {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hk : 2 ≤ k) (hSig : h.IsStronglyESSSigma k) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞)) (hSigma : P.sigma k = 1) :
    h.IsStronglyESSSigmaWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  refine hSig.wrt_of_allowed hSuit hChi ?_
  rw [hSigma, Nat.sub_self]
  refine eventually_atTop.mpr ⟨(k - 1) * m₀, fun n hn ↦ ?_⟩
  rw [apexTuranGraph_zero]
  exact hm₀ m₀ le_rfl (turanGraph n (k - 1))
    (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)

private lemma allowed_of_isApexMultipartite_of_isMonotone_sigma_le_two {P : GraphPartition}
    {k n : ℕ} (hk : 2 ≤ k) (hMon : P.IsMonotone) (hSk : P.IsSuitableAt k)
    (hSigma : P.sigma k ≤ 2) {T : SimpleGraph (Fin n)}
    (hT : IsApexMultipartiteWithParts (k - 1) (P.sigma k - 1) T) :
    P.allowed T := by
  have hpos := (P.exists_forbidden_completeMultipartite_of_isSuitableAt hSk).1
  rcases (by omega : P.sigma k = 1 ∨ P.sigma k = 2) with h1 | h2
  · rw [h1, Nat.sub_self] at hT
    obtain ⟨S, hScard, _, V, _, ⟨iso⟩⟩ := hT
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
    let topIso : T ≃g T.induce (Sᶜ : Set (Fin n)) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x, by simp [hSempty]⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    have hcm : IsCompleteMultipartiteWithParts (k - 1) T :=
      ⟨V, inferInstance, ⟨topIso.trans iso⟩⟩
    exact hMon.isHereditary.allowed_completeMultipartite_of_isSuitableAt hSk hcm
  · rw [h2, show 2 - 1 = 1 by rfl] at hT
    obtain ⟨S, hScard, _, V, _, ⟨iso⟩⟩ := hT
    let m : ℕ := max 1 n
    have hm1 : 1 ≤ m := le_max_left 1 n
    let U := unbalancedMultipartiteGraph k 1 m
    have hU_all : P.allowed U := by
      by_contra hnot
      have hU_cm : IsCompleteMultipartiteWithParts k U :=
        ⟨fun i ↦ Fin (if i.1 = 0 then 1 else m), fun _ ↦ inferInstance, ⟨Iso.refl⟩⟩
      have hU_chi : U.chromaticNumber = (k : ℕ∞) :=
        chromaticNumber_unbalancedMultipartiteGraph le_rfl (Or.inr hm1)
      have hU_sig : minColorClassCard U = 1 :=
        minColorClassCard_unbalancedMultipartiteGraph (by omega) le_rfl hm1
      have hU_free : ∀ ⦃W : Type⦄ [Fintype W] (G : SimpleGraph W), P.allowed G → U.Free G :=
        fun _ _ _ hG hUG ↦ hnot (hMon hUG hG)
      have hle : P.sigma k ≤ 1 := by
        rw [GraphPartition.sigma_def, ← hU_sig]
        exact Nat.sInf_le ⟨_, inferInstance, U, hU_cm, hU_chi, hU_free, rfl⟩
      omega
    have hsub : T ⊑ U := by
      classical
      let c₀ : Fin n → Fin k := fun x ↦
        if hx : x ∈ S then ⟨0, by omega⟩
        else ⟨(iso ⟨x, hx⟩).1.1 + 1, by omega⟩
      let C₀ : T.Coloring (Fin k) := Coloring.mk c₀ fun {x y} hxy ↦ by
        dsimp only [c₀]
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hScard
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
          exact (T.loopless.irrefl _ hxy).elim
        · simp [hx, hy, Fin.ext_iff]
        · simp [hx, hy, Fin.ext_iff]
        · simp only [hx, hy, ↓reduceDIte, ne_eq, Fin.ext_iff, add_left_inj]
          have hadj : (T.induce (Sᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact Fin.val_ne_of_ne (iso.map_rel_iff.mpr hadj)
      let fib (i : Fin k) : Finset (Fin n) := Finset.univ.filter (fun x ↦ C₀ x = i)
      have hfib_le (i : Fin k) : (fib i).card ≤ if i.1 = 0 then 1 else m := by
        split_ifs with hi0
        · have hsubS : fib i ⊆ S := fun x hx ↦ by
            have hcx : c₀ x = i := (Finset.mem_filter.mp hx).2
            by_contra hxS
            have hval := congrArg Fin.val hcx
            simp [c₀, hxS, hi0] at hval
          exact (Finset.card_le_card hsubS).trans hScard.le
        · exact (Finset.card_filter_le _ _).trans (by simp [m])
      have hemb (i : Fin k) : Nonempty (fib i ↪ Fin (if i.1 = 0 then 1 else m)) := by
        rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe]
        exact hfib_le i
      let φ (i : Fin k) : fib i ↪ Fin (if i.1 = 0 then 1 else m) := Classical.arbitrary _
      refine ⟨⟨⟨fun x ↦ ⟨C₀ x, φ (C₀ x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩,
        fun {x y} hxy ↦ C₀.valid hxy⟩, fun x y heq ↦ ?_⟩⟩
      have hsub_eq : ∀ {i₁ i₂ : Fin k} (_ : i₁ = i₂) (a₁ : fib i₁) (a₂ : fib i₂),
          HEq (φ i₁ a₁) (φ i₂ a₂) → (a₁ : Fin n) = (a₂ : Fin n) := by
        rintro i₁ i₂ rfl a₁ a₂ ha; exact congrArg Subtype.val ((φ i₁).injective (eq_of_heq ha))
      exact hsub_eq (congrArg Sigma.fst heq) _ _ (Sigma.ext_iff.mp heq).2
    exact hMon hsub hU_all

/-- **Theorem 2.2 (unconditional weak transfer for monotone partitions with `P.sigma k ≤ 2`)**:
if `h` is weakly `k`-ESS-sigma and `P` is a monotone suitable `GraphPartition` with abstract
chromatic number `k` and `P.sigma k ≤ 2`, then `h` is weakly `k`-ESS-sigma with respect to `P`. -/
theorem GraphParameter.IsWeaklyESSSigma.wrt_of_isMonotone_of_sigma_le_two {h : GraphParameter}
    {k : ℕ} {P : GraphPartition} (hSig : h.IsWeaklyESSSigma k) (hMon : P.IsMonotone)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hSigma : P.sigma k ≤ 2) : h.IsWeaklyESSSigmaWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  exact hSig.wrt_of_allowed hSuit hChi (Eventually.of_forall fun _ _ hT ↦
    allowed_of_isApexMultipartite_of_isMonotone_sigma_le_two hSig.two_le hMon hSk hSigma hT)

/-- **Theorem 2.2 (unconditional strong transfer for monotone partitions with `P.sigma k ≤ 2`)**:
if `2 ≤ k`, `h` is strongly `k`-ESS-sigma, and `P` is a monotone suitable `GraphPartition` with
abstract chromatic number `k` and `P.sigma k ≤ 2`, then `h` is strongly `k`-ESS-sigma with respect
to `P`. -/
theorem GraphParameter.IsStronglyESSSigma.wrt_of_isMonotone_of_sigma_le_two {h : GraphParameter}
    {k : ℕ} {P : GraphPartition} (hk : 2 ≤ k) (hSig : h.IsStronglyESSSigma k)
    (hMon : P.IsMonotone) (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    (hSigma : P.sigma k ≤ 2) : h.IsStronglyESSSigmaWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  refine hSig.wrt_of_allowed hSuit hChi ((eventually_ge_atTop (P.sigma k - 1)).mono fun n hn ↦ ?_)
  exact allowed_of_isApexMultipartite_of_isMonotone_sigma_le_two hk hMon hSk hSigma
    (isApexMultipartiteWithParts_apexTuranGraph hn (Or.inl (by omega)))

/-! #### Theorem 2.2 Counterexamples -/

private def splitTuranGraph (n t : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < t ∧ t ≤ v.1) ∨ (v.1 < t ∧ t ≤ u.1) ∨
    (t ≤ u.1 ∧ t ≤ v.1 ∧ (u.1 - t) % 2 ≠ (v.1 - t) % 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩ <;> omega⟩

private lemma splitTuranGraph_zero (n : ℕ) :
    splitTuranGraph n 0 = apexTuranGraph n 2 0 := by
  rw [apexTuranGraph_zero]
  ext u v
  change ((u.1 < 0 ∧ 0 ≤ v.1) ∨ (v.1 < 0 ∧ 0 ≤ u.1) ∨
    (0 ≤ u.1 ∧ 0 ≤ v.1 ∧ (u.1 - 0) % 2 ≠ (v.1 - 0) % 2)) ↔ (turanGraph n 2).Adj u v
  simp [turanGraph_adj]

private lemma splitTuranGraph_one (n : ℕ) :
    splitTuranGraph n 1 = apexTuranGraph n 2 1 := by
  ext u v
  change ((u.1 < 1 ∧ 1 ≤ v.1) ∨ (v.1 < 1 ∧ 1 ≤ u.1) ∨
    (1 ≤ u.1 ∧ 1 ≤ v.1 ∧ (u.1 - 1) % 2 ≠ (v.1 - 1) % 2)) ↔ _
  rw [apexTuranGraph_adj]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h3⟩)
    · exact ⟨by intro heq; subst heq; omega, Or.inl h1⟩
    · exact ⟨by intro heq; subst heq; omega, Or.inr (Or.inl h1)⟩
    · exact ⟨by intro heq; subst heq; exact h3 rfl, Or.inr (Or.inr h3)⟩
  · rintro ⟨hne, h1 | h1 | h3⟩
    · refine Or.inl ⟨h1, ?_⟩
      by_contra hv; exact hne (Fin.ext (by omega))
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      by_contra hu; exact hne (Fin.ext (by omega))
    · by_cases hu : u.1 < 1
      · refine Or.inl ⟨hu, ?_⟩; by_contra hv; exact hne (Fin.ext (by omega))
      · by_cases hv : v.1 < 1
        · refine Or.inr (Or.inl ⟨hv, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, h3⟩)

private lemma splitTuranGraph_le_apexTuranGraph (n t : ℕ) :
    splitTuranGraph n t ≤ apexTuranGraph n 2 t := by
  intro u v h
  have hne : u ≠ v := (splitTuranGraph n t).ne_of_adj h
  rw [apexTuranGraph_adj]
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩
  · exact ⟨hne, Or.inl h1⟩
  · exact ⟨hne, Or.inr (Or.inl h1)⟩
  · exact ⟨hne, Or.inr (Or.inr h3)⟩

private noncomputable def univVertCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (@Finset.filter V (fun u ↦ ∀ v : V, v ≠ u → G.Adj u v) (Classical.decPred _) Finset.univ).card

private lemma univVertCard_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    univVertCard G = 0 ↔ ∀ u : V, ¬ ∀ v : V, v ≠ u → G.Adj u v := by
  dsimp only [univVertCard]
  rw [Finset.card_eq_zero, @Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
  simp

private lemma univVertCard_pos_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 < univVertCard G ↔ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v := by
  dsimp only [univVertCard]
  rw [Finset.card_pos, Finset.Nonempty]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

private lemma univVertCard_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    univVertCard G₁ = univVertCard G₂ := by
  dsimp only [univVertCard]
  refine Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun u' hu' ↦ ⟨e.symm u', ?_, e.apply_symm_apply u'⟩)
  · simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and] at hu ⊢
    intro v hv
    have hne : e.symm v ≠ u := fun h ↦ hv (by simpa [h] using (e.apply_symm_apply v).symm)
    simpa using e.map_rel_iff.mpr (hu (e.symm v) hne)
  · simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and] at hu' ⊢
    intro v hv
    have hne : e v ≠ u' := fun h ↦ hv (by simp [← h])
    exact e.map_rel_iff.mp (by simpa using hu' (e v) hne)

private lemma exists_nonadj_parity_partner {n t : ℕ} (hn : t + 4 ≤ n) {u : Fin n} (hu : t ≤ u.1) :
    ∃ v : Fin n, v ≠ u ∧ t ≤ v.1 ∧ (u.1 - t) % 2 = (v.1 - t) % 2 := by
  by_cases hlt : u.1 + 2 < n
  · refine ⟨⟨u.1 + 2, hlt⟩, by simp [Fin.ext_iff], by dsimp; omega, ?_⟩
    dsimp; omega
  · refine ⟨⟨u.1 - 2, by omega⟩, by simp [Fin.ext_iff]; omega, by dsimp; omega, ?_⟩
    dsimp; omega

private lemma univVertCard_apexTuranGraph {n t : ℕ} (hn : t + 4 ≤ n) :
    univVertCard (apexTuranGraph n 2 t) = t := by
  dsimp only [univVertCard]
  trans (Finset.univ : Finset (Fin t)).card
  · refine Finset.card_bij
      (fun u hu ↦ ⟨u.1, by
        have hu' : ∀ v : Fin n, v ≠ u → (apexTuranGraph n 2 t).Adj u v :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu |>.2
        by_contra hge
        obtain ⟨v, hv_ne, hv_ge, hv_mod⟩ := exists_nonadj_parity_partner hn (u := u) (by omega)
        have hadj := (apexTuranGraph_adj.mp (hu' v hv_ne)).2
        rcases hadj with h | h | h <;> omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
      (fun i _ ↦ ⟨⟨i.1, by omega⟩,
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ _, fun v hne ↦ ⟨hne.symm, Or.inl i.2⟩⟩,
        rfl⟩)
  · simp

private lemma univVertCard_splitTuranGraph_of_two_le {n t : ℕ} (ht : 2 ≤ t) (hn : t + 4 ≤ n) :
    univVertCard (splitTuranGraph n t) = 0 := by
  rw [univVertCard_eq_zero_iff]
  intro u hu
  by_cases hlt : u.1 < t
  · by_cases hu0 : u.1 = 0
    · let v : Fin n := ⟨1, by omega⟩
      have hne : v ≠ u := fun h ↦ by have hv := congrArg Fin.val h; simp [v, hu0] at hv
      have hadj := hu v hne
      change (u.1 < t ∧ t ≤ 1) ∨ (1 < t ∧ t ≤ u.1) ∨ _ at hadj
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ <;> omega
    · let v : Fin n := ⟨0, by omega⟩
      have hne : v ≠ u := fun h ↦ hu0 (congrArg Fin.val h).symm
      have hadj := hu v hne
      change (u.1 < t ∧ t ≤ 0) ∨ (0 < t ∧ t ≤ u.1) ∨ _ at hadj
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ <;> omega
  · obtain ⟨v, hv_ne, hv_ge, hv_mod⟩ := exists_nonadj_parity_partner hn (u := u) (by omega)
    have hadj := hu v hv_ne
    change (u.1 < t ∧ t ≤ v.1) ∨ (v.1 < t ∧ t ≤ u.1) ∨ _ at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega

private lemma top_three_isContained_splitTuranGraph {n t : ℕ} (ht : 1 ≤ t) (hn : t + 2 ≤ n) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ splitTuranGraph n t := by
  let fVal (i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then t else t + 1
  have hf_lt (a : Fin 3) : fVal a.1 < n := by dsimp [fVal]; split_ifs <;> omega
  let f (a : Fin 3) : Fin n := ⟨fVal a.1, hf_lt a⟩
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b heq ↦ ?_⟩⟩
  · have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    have ha := a.2; have hb := b.2
    change (fVal a.1 < t ∧ t ≤ fVal b.1) ∨ (fVal b.1 < t ∧ t ≤ fVal a.1) ∨
      (t ≤ fVal a.1 ∧ t ≤ fVal b.1 ∧ (fVal a.1 - t) % 2 ≠ (fVal b.1 - t) % 2)
    rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2) with ha0 | ha1 | ha2 <;>
      rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2) with hb0 | hb1 | hb2
    · exact (hne (ha0.trans hb0.symm)).elim
    · simp only [fVal, ha0, hb1, ↓reduceIte, one_ne_zero]; exact Or.inl ⟨ht, le_rfl⟩
    · simp only [fVal, ha0, hb2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inl ⟨ht, by omega⟩
    · simp only [fVal, ha1, hb0, ↓reduceIte, one_ne_zero]; exact Or.inr (Or.inl ⟨ht, le_rfl⟩)
    · exact (hne (ha1.trans hb1.symm)).elim
    · simp only [fVal, ha1, hb2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · simp only [fVal, ha2, hb0, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inl ⟨ht, by omega⟩)
    · simp only [fVal, ha2, hb1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · exact (hne (ha2.trans hb2.symm)).elim
  · have hval : fVal a.1 = fVal b.1 := congrArg Fin.val heq
    have ha := a.2; have hb := b.2
    ext
    dsimp [fVal] at hval
    split_ifs at hval <;> omega

private lemma eq_of_apexTuranGraph_iso {n t t' : ℕ} (hn : t + 4 ≤ n) (hn' : t' + 4 ≤ n)
    (hiso : Nonempty (apexTuranGraph n 2 t ≃g splitTuranGraph n t') ∨
      Nonempty (apexTuranGraph n 2 t ≃g apexTuranGraph n 2 t')) : t' = t := by
  rcases hiso with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rcases (by omega : t' = 0 ∨ t' = 1 ∨ 2 ≤ t') with rfl | rfl | ht'2
    · rw [splitTuranGraph_zero] at e
      have h := univVertCard_congr e
      rw [univVertCard_apexTuranGraph hn, univVertCard_apexTuranGraph hn'] at h
      exact h.symm
    · rw [splitTuranGraph_one] at e
      have h := univVertCard_congr e
      rw [univVertCard_apexTuranGraph hn, univVertCard_apexTuranGraph hn'] at h
      exact h.symm
    · have h := univVertCard_congr e
      rw [univVertCard_apexTuranGraph hn, univVertCard_splitTuranGraph_of_two_le ht'2 hn'] at h
      subst h
      rw [apexTuranGraph_zero] at e
      have hsub : (⊤ : SimpleGraph (Fin 3)) ⊑ turanGraph n 2 :=
        (top_three_isContained_splitTuranGraph (t := t') (by omega) (by omega)).trans
          e.isContained'
      exact False.elim (free_turanGraph_of_chromaticNumber_eq (by omega) (by simp) n hsub)
  · have h := univVertCard_congr e
    rw [univVertCard_apexTuranGraph hn, univVertCard_apexTuranGraph hn'] at h
    exact h.symm

private lemma splitTuranGraph_free_of_chromaticNumber_three {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hχ : F.chromaticNumber = (3 : ℕ∞)) (n : ℕ) :
    F.Free (splitTuranGraph n (minColorClassCard F - 1)) := by
  classical
  have : Nonempty W := nonempty_of_chromaticNumber_eq_coe (k := 3) (by decide) hχ
  let s : ℕ := minColorClassCard F
  have hs : 1 ≤ s := one_le_minColorClassCard F
  rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
  · change F.Free (splitTuranGraph n (s - 1))
    rw [hs1, Nat.sub_self, splitTuranGraph_zero, apexTuranGraph_zero]
    exact free_turanGraph_of_chromaticNumber_eq (by omega) hχ n
  · rintro ⟨f⟩
    let c₀ : Fin n → Fin 3 := fun u ↦
      if u.1 < s - 1 then 0 else if (u.1 - (s - 1)) % 2 = 0 then 1 else 2
    let C₀ : (splitTuranGraph n (s - 1)).Coloring (Fin 3) := Coloring.mk c₀ fun {u v} huv ↦ by
      dsimp only [c₀]
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
    have htoNat : F.chromaticNumber.toNat = 3 := by simp [hχ]
    let C : F.Coloring (Fin F.chromaticNumber.toNat) :=
      F.recolorOfEquiv (finCongr htoNat.symm) (C₀.comap f.toHom)
    let c_zero : Fin F.chromaticNumber.toNat := finCongr htoNat.symm 0
    let Z : Finset W := Finset.univ.filter (fun w : W ↦ C w = c_zero)
    have hle : s ≤ Z.card := Nat.sInf_le ⟨C, c_zero, rfl⟩
    have hlt_map : ∀ w ∈ Z, (f w).1 < s - 1 := by
      intro w hw
      have hcw : C₀ (f w) = 0 := (finCongr htoNat.symm).injective (Finset.mem_filter.mp hw).2
      change (if (f w).1 < s - 1 then (0 : Fin 3) else
        if ((f w).1 - (s - 1)) % 2 = 0 then 1 else 2) = 0 at hcw
      by_contra hge
      split_ifs at hcw <;> contradiction
    have hcard_ub : Z.card ≤ s - 1 := by
      rw [← Fintype.card_fin (s - 1), ← Finset.card_univ]
      exact Finset.card_le_card_of_injOn
        (fun w ↦ if hw : w ∈ Z then ⟨(f w).1, hlt_map w hw⟩ else ⟨0, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun w₁ hw₁ w₂ hw₂ heq ↦ by
          have hw₁' : w₁ ∈ Z := hw₁
          have hw₂' : w₂ ∈ Z := hw₂
          simp only [hw₁', hw₂', ↓reduceDIte, Fin.mk.injEq] at heq
          exact f.injective (Fin.ext heq))
    omega

private lemma unbalancedMultipartiteGraph_isContained_splitTuranGraph {s t m n : ℕ}
    (hst : s ≤ t) (hmn : t + 2 * m ≤ n) :
    unbalancedMultipartiteGraph 3 s m ⊑ splitTuranGraph n t := by
  let gVal (i j : ℕ) : ℕ := if i = 0 then j else if i = 1 then t + 2 * j else t + 2 * j + 1
  have hg_lt (x : Σ i : Fin 3, Fin (if i.1 = 0 then s else m)) : gVal x.1.1 x.2.1 < n := by
    have hi := x.1.2; have hj := x.2.2
    dsimp only [gVal]
    split_ifs with h0 h1 <;> simp only [h0, ↓reduceIte] at hj <;> omega
  let g (x : Σ i : Fin 3, Fin (if i.1 = 0 then s else m)) : Fin n := ⟨gVal x.1.1 x.2.1, hg_lt x⟩
  refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ ?_⟩⟩
  · rw [unbalancedMultipartiteGraph_adj] at hxy
    have hne : x.1.1 ≠ y.1.1 := Fin.val_ne_of_ne hxy
    have hxi := x.1.2; have hyi := y.1.2
    have hxj := x.2.2; have hyj := y.2.2
    change (gVal x.1.1 x.2.1 < t ∧ t ≤ gVal y.1.1 y.2.1) ∨
      (gVal y.1.1 y.2.1 < t ∧ t ≤ gVal x.1.1 x.2.1) ∨
      (t ≤ gVal x.1.1 x.2.1 ∧ t ≤ gVal y.1.1 y.2.1 ∧
        (gVal x.1.1 x.2.1 - t) % 2 ≠ (gVal y.1.1 y.2.1 - t) % 2)
    rcases (by omega : x.1.1 = 0 ∨ x.1.1 = 1 ∨ x.1.1 = 2) with hx0 | hx1 | hx2 <;>
      rcases (by omega : y.1.1 = 0 ∨ y.1.1 = 1 ∨ y.1.1 = 2) with hy0 | hy1 | hy2
    · exact (hne (hx0.trans hy0.symm)).elim
    · simp only [hx0, ↓reduceIte] at hxj
      simp only [gVal, hx0, hy1, ↓reduceIte, one_ne_zero]
      exact Or.inl ⟨by omega, by omega⟩
    · simp only [hx0, ↓reduceIte] at hxj
      simp only [gVal, hx0, hy2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inl ⟨by omega, by omega⟩
    · simp only [hy0, ↓reduceIte] at hyj
      simp only [gVal, hx1, hy0, ↓reduceIte, one_ne_zero]
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact (hne (hx1.trans hy1.symm)).elim
    · simp only [gVal, hx1, hy2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · simp only [hy0, ↓reduceIte] at hyj
      simp only [gVal, hx2, hy0, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · simp only [gVal, hx2, hy1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · exact (hne (hx2.trans hy2.symm)).elim
  · have hval : gVal x.1.1 x.2.1 = gVal y.1.1 y.2.1 := congrArg Fin.val heq
    have hxi := x.1.2; have hyi := y.1.2
    have hxj := x.2.2; have hyj := y.2.2
    have hfst : x.1 = y.1 := by
      ext
      rcases (by omega : x.1.1 = 0 ∨ x.1.1 = 1 ∨ x.1.1 = 2) with hx0 | hx1 | hx2 <;>
        rcases (by omega : y.1.1 = 0 ∨ y.1.1 = 1 ∨ y.1.1 = 2) with hy0 | hy1 | hy2
      · exact hx0.trans hy0.symm
      · simp only [hx0, ↓reduceIte] at hxj
        simp only [gVal, hx0, hy1, ↓reduceIte, one_ne_zero] at hval; omega
      · simp only [hx0, ↓reduceIte] at hxj
        simp only [gVal, hx0, hy2, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hval; omega
      · simp only [hy0, ↓reduceIte] at hyj
        simp only [gVal, hx1, hy0, ↓reduceIte, one_ne_zero] at hval; omega
      · exact hx1.trans hy1.symm
      · simp only [gVal, hx1, hy2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
          Nat.reduceEqDiff] at hval; omega
      · simp only [hy0, ↓reduceIte] at hyj
        simp only [gVal, hx2, hy0, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hval; omega
      · simp only [gVal, hx2, hy1, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
          Nat.reduceEqDiff] at hval; omega
      · exact hx2.trans hy2.symm
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    dsimp only at hfst; subst hfst
    congr 1; ext
    dsimp only [gVal] at hval
    split_ifs at hval <;> omega

private noncomputable def sigmaIndexSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset ℕ :=
  @Finset.filter ℕ (fun t ↦
    3 * t + 4 ≤ Fintype.card V ∧
      (Nonempty (G ≃g splitTuranGraph (Fintype.card V) t) ∨
        Nonempty (G ≃g apexTuranGraph (Fintype.card V) 2 t)))
    (Classical.decPred _) (Finset.range (Fintype.card V))

private lemma mem_sigmaIndexSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℕ} :
    t ∈ sigmaIndexSet G ↔
      t < Fintype.card V ∧ 3 * t + 4 ≤ Fintype.card V ∧
        (Nonempty (G ≃g splitTuranGraph (Fintype.card V) t) ∨
          Nonempty (G ≃g apexTuranGraph (Fintype.card V) 2 t)) := by
  simp [sigmaIndexSet, @Finset.mem_filter _ _ (Classical.decPred _)]

private lemma sigmaIndexSet_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    sigmaIndexSet G₁ = sigmaIndexSet G₂ := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e.toEquiv
  ext t
  rw [mem_sigmaIndexSet_iff, mem_sigmaIndexSet_iff, hcard]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  · exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

private noncomputable def sigmaCounterexampleParam : GraphParameter where
  toFun {V} _ G :=
    let S := sigmaIndexSet G
    if hS : S.Nonempty then (Fintype.card V : ℝ) ^ 2 + ((S.max' hS : ℕ) : ℝ) else 0
  congr_iso {V W} _ _ G H e := by
    dsimp only
    rw [Fintype.card_congr e.toEquiv, sigmaIndexSet_congr e]

private lemma sigmaCounterexampleParam_apply {V : Type} [Fintype V] (G : SimpleGraph V) :
    sigmaCounterexampleParam G =
      if hS : (sigmaIndexSet G).Nonempty then
        (Fintype.card V : ℝ) ^ 2 + (((sigmaIndexSet G).max' hS : ℕ) : ℝ)
      else 0 :=
  rfl

private lemma sigmaCounterexampleParam_apexTuranGraph {n t : ℕ} (ht : 3 * t + 4 ≤ n) :
    sigmaCounterexampleParam (apexTuranGraph n 2 t) = (n : ℝ) ^ 2 + (t : ℝ) := by
  have hmem : t ∈ sigmaIndexSet (apexTuranGraph n 2 t) := by
    rw [mem_sigmaIndexSet_iff, Fintype.card_fin]
    exact ⟨by omega, ht, Or.inr ⟨Iso.refl⟩⟩
  have hsub : ∀ t' ∈ sigmaIndexSet (apexTuranGraph n 2 t), t' = t := by
    intro t' ht'
    rw [mem_sigmaIndexSet_iff, Fintype.card_fin] at ht'
    exact eq_of_apexTuranGraph_iso (by omega) (by omega) ht'.2.2
  have hS_ne : (sigmaIndexSet (apexTuranGraph n 2 t)).Nonempty := ⟨t, hmem⟩
  have hmax : (sigmaIndexSet (apexTuranGraph n 2 t)).max' hS_ne = t :=
    le_antisymm (Finset.max'_le _ _ _ fun t' ht' ↦ (hsub t' ht').le) (Finset.le_max' _ _ hmem)
  rw [sigmaCounterexampleParam_apply]
  split_ifs
  rw [Fintype.card_fin, hmax]

private lemma le_sigmaCounterexampleParam_splitTuranGraph {n t : ℕ} (ht : 3 * t + 4 ≤ n) :
    (n : ℝ) ^ 2 + (t : ℝ) ≤ sigmaCounterexampleParam (splitTuranGraph n t) := by
  have hmem : t ∈ sigmaIndexSet (splitTuranGraph n t) := by
    rw [mem_sigmaIndexSet_iff, Fintype.card_fin]
    exact ⟨by omega, ht, Or.inl ⟨Iso.refl⟩⟩
  have hS_ne : (sigmaIndexSet (splitTuranGraph n t)).Nonempty := ⟨t, hmem⟩
  rw [sigmaCounterexampleParam_apply]
  split_ifs
  rw [Fintype.card_fin]
  have hle : (t : ℝ) ≤ (((sigmaIndexSet (splitTuranGraph n t)).max' hS_ne : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_max' _ _ hmem
  linarith

private lemma isStronglyESSSigma_sigmaCounterexampleParam :
    sigmaCounterexampleParam.IsStronglyESSSigma 3 := by
  intro W _ F hF
  have : Nonempty W := nonempty_of_chromaticNumber_eq_coe (k := 3) (by decide) hF
  let s : ℕ := minColorClassCard F
  have hs : 1 ≤ s := one_le_minColorClassCard F
  let m : ℕ := Fintype.card W
  refine eventually_atTop.mpr ⟨3 * s + 3 * m + 4, fun n hn ↦ ?_⟩
  have ht_bound : 3 * (s - 1) + 4 ≤ n := by omega
  rw [show 3 - 1 = 2 by rfl, show minColorClassCard F = s from rfl,
    sigmaCounterexampleParam_apexTuranGraph ht_bound]
  have hlow : (n : ℝ) ^ 2 + ((s - 1 : ℕ) : ℝ) ≤ turanTypeFun sigmaCounterexampleParam n F :=
    (le_sigmaCounterexampleParam_splitTuranGraph ht_bound).trans
      (le_turanTypeFun sigmaCounterexampleParam
        (splitTuranGraph_free_of_chromaticNumber_three hF n))
  refine le_antisymm ?_ hlow
  rw [turanTypeFun_def]
  refine csSup_le ⟨sigmaCounterexampleParam (splitTuranGraph n (s - 1)),
      splitTuranGraph n (s - 1), splitTuranGraph_free_of_chromaticNumber_three hF n, rfl⟩ ?_
  rintro _ ⟨G, hGF, rfl⟩
  dsimp only
  rw [sigmaCounterexampleParam_apply]
  split_ifs with hS
  · rw [Fintype.card_fin]
    let t := (sigmaIndexSet G).max' hS
    have ht_mem : t ∈ sigmaIndexSet G := Finset.max'_mem _ hS
    have ht_lt : t < s := by
      by_contra! hst
      have ht_info := mem_sigmaIndexSet_iff.mp ht_mem
      rw [Fintype.card_fin] at ht_info
      have ht3 : 3 * t + 4 ≤ n := ht_info.2.1
      have ht2m : t + 2 * m ≤ n := by omega
      have hFU : F ⊑ unbalancedMultipartiteGraph 3 s m :=
        isContained_unbalancedMultipartiteGraph hF le_rfl le_rfl
      have hUS : unbalancedMultipartiteGraph 3 s m ⊑ splitTuranGraph n t :=
        unbalancedMultipartiteGraph_isContained_splitTuranGraph hst ht2m
      rcases ht_info.2.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact hGF ((hFU.trans hUS).trans e.isContained')
      · obtain ⟨c⟩ := hUS
        have hUA : unbalancedMultipartiteGraph 3 s m ⊑ apexTuranGraph n 2 t :=
          ⟨⟨⟨c, fun h ↦ splitTuranGraph_le_apexTuranGraph n t (c.toHom.map_adj h)⟩,
            c.injective⟩⟩
        exact hGF ((hFU.trans hUA).trans e.isContained')
    have hle : (((sigmaIndexSet G).max' hS : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show t ≤ s - 1 by omega)
    linarith
  · positivity

private lemma chromaticNumber_completeEquipartiteGraph_eq {k t : ℕ} (ht : 1 ≤ t) :
    (completeEquipartiteGraph k t).chromaticNumber = (k : ℕ∞) := by
  let e : completeEquipartiteGraph k t ≃g completeMultipartiteGraph (fun _ : Fin k ↦ Fin t) :=
    { toEquiv := (Equiv.sigmaEquivProd (Fin k) (Fin t)).symm, map_rel_iff' := by simp }
  rw [chromaticNumber_congr e]
  simpa [Fintype.card_fin] using
    completeMultipartiteGraph.chromaticNumber (fun _ : Fin k ↦ Fin t) (fun _ ↦ ⟨0, ht⟩)

private def addIsolatedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> [exact h; exact h; exact h; exact h.symm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> [exact h; exact G.loopless.irrefl _ h]⟩

private def sigmaCounterexamplePartition : GraphPartition :=
  GraphPartition.ofAllowed
    (fun ⦃V⦄ G ↦ (completeEquipartiteGraph 3 2).Free G ∧
      ∀ u : V, ¬ ∀ v : V, v ≠ u → G.Adj u v)
    (fun V W G H e ⟨hfree, hnu⟩ ↦ by
      refine ⟨(free_congr .refl e).mp hfree, fun u hu ↦ hnu (e.symm u) fun v hv ↦ ?_⟩
      have hne : e v ≠ u := fun h ↦ hv (by simp [← h])
      exact e.map_rel_iff.mp (by simpa using hu (e v) hne))

private lemma isSuitableAt_sigmaCounterexamplePartition :
    sigmaCounterexamplePartition.IsSuitableAt 3 := by
  refine ⟨by omega, eventually_atTop.mpr ⟨2, fun n hn V _ G hG ↦ ?_⟩,
    eventually_atTop.mpr ⟨6, fun n hn V _ G hG hsub ↦ ?_⟩⟩
  · obtain ⟨Vp, _, hcard, ⟨iso⟩⟩ := hG
    have hcol : G.Colorable 2 :=
      by simpa using (completeMultipartiteGraph.colorable Vp).of_hom iso.toHom
    have hnotcol : ¬ (completeEquipartiteGraph 3 2).Colorable 2 := by
      rw [← chromaticNumber_le_iff_colorable,
        chromaticNumber_completeEquipartiteGraph_eq (by omega)]
      decide
    refine ⟨free_of_colorable hnotcol hcol, fun u hu ↦ ?_⟩
    let i := (iso u).1
    have h1lt : 1 < Fintype.card (Vp i) := lt_of_lt_of_le (by omega) (hcard i)
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h1lt (iso u).2
    let v := iso.symm ⟨i, y⟩
    have hv_ne : v ≠ u := fun h ↦ hy (by
      have hiso : (⟨i, y⟩ : Σ j, Vp j) = iso u := by simpa [v] using congrArg iso h
      exact eq_of_heq (Sigma.mk.inj_iff.mp hiso).2)
    have hadj : (completeMultipartiteGraph Vp).Adj (iso u) (iso v) :=
      iso.map_rel_iff.mpr (hu v hv_ne)
    simp [v, i] at hadj
  · have hmin : IsCompleteMultipartiteWithMinPart 3 2 (turanGraph n 3) :=
      isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn
    exact hG.1 ((completeEquipartiteGraph_isContained_of_minPart hmin).trans hsub)

private lemma sigma_sigmaCounterexamplePartition :
    sigmaCounterexamplePartition.sigma 3 = 2 := by
  have hce_cm : IsCompleteMultipartiteWithParts 3 (completeEquipartiteGraph 3 2) :=
    isCompleteMultipartiteWithParts_completeEquipartiteGraph 3 2
  have hce_chi : (completeEquipartiteGraph 3 2).chromaticNumber = (3 : ℕ∞) :=
    chromaticNumber_completeEquipartiteGraph_eq (by omega)
  have hce_sig : minColorClassCard (completeEquipartiteGraph 3 2) = 2 :=
    minColorClassCard_completeEquipartiteGraph (by omega) (by omega)
  have hce_free : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
      sigmaCounterexamplePartition.allowed G → (completeEquipartiteGraph 3 2).Free G :=
    fun _ _ _ hG ↦ hG.1
  have hub : sigmaCounterexamplePartition.sigma 3 ≤ 2 := by
    rw [GraphPartition.sigma_def, ← hce_sig]
    exact Nat.sInf_le ⟨_, inferInstance, completeEquipartiteGraph 3 2,
      hce_cm, hce_chi, hce_free, rfl⟩
  refine le_antisymm hub ?_
  rw [GraphPartition.sigma_def]
  refine le_csInf ⟨2, _, inferInstance, completeEquipartiteGraph 3 2,
    hce_cm, hce_chi, hce_free, hce_sig.symm⟩ ?_
  rintro _ ⟨W, _, T, _, hT_chi, hT_free, rfl⟩
  by_contra! hlt
  have : Nonempty W := nonempty_of_chromaticNumber_eq_coe (k := 3) (by decide) hT_chi
  have hpos := one_le_minColorClassCard T
  have hT1 : minColorClassCard T = 1 := by omega
  let m : ℕ := max 1 (Fintype.card W)
  let U := unbalancedMultipartiteGraph 3 1 m
  let G := addIsolatedGraph U
  have hTU : T ⊑ U := isContained_unbalancedMultipartiteGraph hT_chi hT1.le (le_max_right _ _)
  have hUG : U ⊑ G := ⟨⟨⟨some, fun {_ _} h ↦ h⟩, Option.some_injective _⟩⟩
  have hG_free : (completeEquipartiteGraph 3 2).Free G := by
    rintro ⟨f⟩
    have hsome : ∀ x : Fin 3 × Fin 2, ∃ y, f x = some y := fun x ↦ by
      let x' : Fin 3 × Fin 2 := (⟨(x.1.1 + 1) % 3, by omega⟩, 0)
      have hadj : (completeEquipartiteGraph 3 2).Adj x x' := by
        simp only [completeEquipartiteGraph_adj, ne_eq, Fin.ext_iff]
        dsimp [x']; omega
      have hGadj : G.Adj (f x) (f x') := f.toHom.map_adj hadj
      cases hfx : f x with
      | none => rw [hfx] at hGadj; exact False.elim hGadj
      | some y => exact ⟨y, rfl⟩
    choose g hg using hsome
    have hsubU : completeEquipartiteGraph 3 2 ⊑ U :=
      ⟨⟨⟨g, fun {a b} hab ↦ by
          have hadj : G.Adj (f a) (f b) := f.toHom.map_adj hab
          rw [hg a, hg b] at hadj; exact hadj⟩,
        fun a b heq ↦ f.injective (by
          have hfa := hg a; have hfb := hg b
          have hge : g a = g b := heq
          exact hfa.trans (congrArg some hge |>.trans hfb.symm))⟩⟩
    have hU_chi : U.chromaticNumber = (3 : ℕ∞) :=
      chromaticNumber_unbalancedMultipartiteGraph le_rfl (Or.inr (le_max_left 1 _))
    have hU_sig : minColorClassCard U = 1 :=
      minColorClassCard_unbalancedMultipartiteGraph (by omega) le_rfl (le_max_left 1 _)
    have hle := minColorClassCard_mono_of_isContained (k := 3) (by decide) hsubU hce_chi hU_chi
    simp [hce_sig, hU_sig] at hle
  have hG_nu : ∀ u : Option (Σ i : Fin 3, Fin (if i.1 = 0 then 1 else m)),
      ¬ ∀ v, v ≠ u → G.Adj u v := by
    intro u hu
    cases u with
    | none =>
      let v : Option (Σ i : Fin 3, Fin (if i.1 = 0 then 1 else m)) := some ⟨0, ⟨0, by simp⟩⟩
      exact hu v (by simp [v])
    | some _ =>
      exact hu none (by simp)
  exact hT_free G ⟨hG_free, hG_nu⟩ (hTU.trans hUG)

/-- **Theorem 2.2 counterexample**: there exist a `GraphParameter` `h` and a suitable
`GraphPartition` `P` of abstract chromatic number `3` such that `h` is strongly `3`-ESS-sigma (and
hence weakly `3`-ESS-sigma), yet `h` is neither weakly nor strongly `3`-ESS-sigma with respect to
`P`. -/
theorem exists_counterexample_stronglyESSSigma_suitable :
    ∃ (h : GraphParameter) (P : GraphPartition),
      h.IsStronglyESSSigma 3 ∧ P.IsSuitable ∧ P.abstractChromaticNumber = 3 ∧
      ¬ h.IsWeaklyESSSigmaWrt 3 P ∧ ¬ h.IsStronglyESSSigmaWrt 3 P := by
  have hSk := isSuitableAt_sigmaCounterexamplePartition
  have hSuit : sigmaCounterexamplePartition.IsSuitable := Or.inr ⟨3, hSk⟩
  have hChi : sigmaCounterexamplePartition.abstractChromaticNumber = 3 :=
    hSk.abstractChromaticNumber_eq
  have hP_val : ∀ᶠ n in atTop,
      partitionTuranFun sigmaCounterexampleParam n sigmaCounterexamplePartition = (n : ℝ) ^ 2 := by
    refine eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩
    have htur_all : sigmaCounterexamplePartition.allowed (turanGraph n 2) := by
      have hnotcol : ¬ (completeEquipartiteGraph 3 2).Colorable 2 := by
        rw [← chromaticNumber_le_iff_colorable,
          chromaticNumber_completeEquipartiteGraph_eq (by omega)]; decide
      have hcard0 : univVertCard (apexTuranGraph n 2 0) = 0 :=
        univVertCard_apexTuranGraph (by omega)
      rw [apexTuranGraph_zero, univVertCard_eq_zero_iff] at hcard0
      exact ⟨free_of_colorable hnotcol (Colorable.turanGraph n 2), hcard0⟩
    have htur_val : sigmaCounterexampleParam (turanGraph n 2) = (n : ℝ) ^ 2 := by
      rw [← apexTuranGraph_zero n 2, sigmaCounterexampleParam_apexTuranGraph (by omega)]
      simp
    refine le_antisymm ?_ (htur_val ▸ le_partitionTuranFun sigmaCounterexampleParam htur_all)
    rw [partitionTuranFun_def]
    refine csSup_le ⟨sigmaCounterexampleParam (turanGraph n 2), turanGraph n 2,
      htur_all, rfl⟩ ?_
    rintro _ ⟨G, hGP, rfl⟩
    dsimp only
    rw [sigmaCounterexampleParam_apply]
    split_ifs with hS
    · rw [Fintype.card_fin]
      let t := (sigmaIndexSet G).max' hS
      have ht_mem : t ∈ sigmaIndexSet G := Finset.max'_mem _ hS
      have ht_info := mem_sigmaIndexSet_iff.mp ht_mem
      rw [Fintype.card_fin] at ht_info
      have ht3 : 3 * t + 4 ≤ n := ht_info.2.1
      have ht0 : t = 0 := by
        rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h0 | h1 | ht2
        · exact h0
        · have hiso : Nonempty (G ≃g apexTuranGraph n 2 1) := by
            rcases ht_info.2.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
            · rw [h1, splitTuranGraph_one] at e; exact ⟨e⟩
            · rw [h1] at e; exact ⟨e⟩
          obtain ⟨e⟩ := hiso
          have hcard1 : univVertCard G = 1 :=
            (univVertCard_congr e).trans (univVertCard_apexTuranGraph (by omega))
          obtain ⟨u, hu⟩ := (univVertCard_pos_iff G).mp (by omega)
          exact False.elim (hGP.2 u hu)
        · have hce_iso : completeEquipartiteGraph 3 2 ≃g unbalancedMultipartiteGraph 3 2 2 :=
            { toEquiv :=
                { toFun := fun x ↦ ⟨x.1, Fin.cast (by split_ifs <;> rfl) x.2⟩
                  invFun := fun y ↦ (y.1, Fin.cast (by split_ifs <;> rfl) y.2)
                  left_inv := fun ⟨_, _⟩ ↦ by simp
                  right_inv := fun ⟨_, _⟩ ↦ by simp }
              map_rel_iff' := Iff.rfl }
          have hUS : unbalancedMultipartiteGraph 3 2 2 ⊑ splitTuranGraph n t :=
            unbalancedMultipartiteGraph_isContained_splitTuranGraph ht2 (by omega)
          rcases ht_info.2.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
          · exact False.elim (hGP.1 ((hce_iso.isContained.trans hUS).trans e.isContained'))
          · obtain ⟨c⟩ := hUS
            have hUA : unbalancedMultipartiteGraph 3 2 2 ⊑ apexTuranGraph n 2 t :=
              ⟨⟨⟨c, fun h ↦ splitTuranGraph_le_apexTuranGraph n t (c.toHom.map_adj h)⟩,
                c.injective⟩⟩
            exact False.elim (hGP.1 ((hce_iso.isContained.trans hUA).trans e.isContained'))
      change (n : ℝ) ^ 2 + (t : ℝ) ≤ (n : ℝ) ^ 2
      rw [ht0]; simp
    · positivity
  have hnot_weak : ¬ sigmaCounterexampleParam.IsWeaklyESSSigmaWrt 3 sigmaCounterexamplePartition :=
    fun ⟨T, hT_apex, hT_eq⟩ ↦ by
      rw [sigma_sigmaCounterexamplePartition, show 3 - 1 = 2 by rfl,
        show 2 - 1 = 1 by rfl] at hT_apex
      obtain ⟨n, hn6, hn_apex, hn_eq, hn_P⟩ :=
        ((eventually_ge_atTop 6).and (hT_apex.and (hT_eq.and hP_val))).exists
      rw [hn_P, sigmaCounterexampleParam_apply] at hn_eq
      split_ifs at hn_eq with hS
      · rw [Fintype.card_fin] at hn_eq
        have hmax0 : (sigmaIndexSet (T n)).max' hS = 0 := by
          have hr : (((sigmaIndexSet (T n)).max' hS : ℕ) : ℝ) = 0 := by linarith
          exact_mod_cast hr
        have h0_mem : 0 ∈ sigmaIndexSet (T n) := hmax0 ▸ Finset.max'_mem _ hS
        have ht_info := mem_sigmaIndexSet_iff.mp h0_mem
        rw [Fintype.card_fin] at ht_info
        have hiso0 : Nonempty (T n ≃g apexTuranGraph n 2 0) := by
          rcases ht_info.2.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
          · rw [splitTuranGraph_zero] at e; exact ⟨e⟩
          · exact ⟨e⟩
        obtain ⟨e⟩ := hiso0
        have hcard0 : univVertCard (T n) = 0 :=
          (univVertCard_congr e).trans (univVertCard_apexTuranGraph (by omega))
        obtain ⟨S₀, hS₀_card, hS₀_univ, _⟩ := hn_apex
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS₀_card
        exact (univVertCard_eq_zero_iff (T n)).mp hcard0 u
          (hS₀_univ u (Finset.mem_singleton_self u))
      · have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        linarith
  exact ⟨sigmaCounterexampleParam, sigmaCounterexamplePartition,
    isStronglyESSSigma_sigmaCounterexampleParam, hSuit, hChi, hnot_weak,
    fun hstr ↦ hnot_weak (hstr.isWeaklyESSSigmaWrt (by omega))⟩

/-- **Clerical-formula counterexample (`main.tex` line 188)**: for the monotone suitable partition
`P` of `(completeEquipartiteGraph 3 2)`-free graphs (`abstractChromaticNumber = 3`,
`P.sigma 3 = 2`), there exists a strongly `3`-ESS-sigma parameter `h` satisfying
`h.IsStronglyESSSigmaWrt 3 P` while the literal `turanGraph n (3 - 1)` formula in line 188 fails
eventually. -/
theorem exists_counterexample_literal_line188_stronglyESSSigma :
    ∃ (h : GraphParameter) (P : GraphPartition),
      h.IsStronglyESSSigma 3 ∧ P.IsMonotone ∧ P.IsSuitable ∧
      P.abstractChromaticNumber = 3 ∧ P.sigma 3 = 2 ∧
      h.IsStronglyESSSigmaWrt 3 P ∧
      ¬ ∀ᶠ n in atTop, partitionTuranFun h n P = h (turanGraph n (3 - 1)) := by
  let F₀ := completeEquipartiteGraph 3 2
  let P : GraphPartition := GraphPartition.ofAllowed
    (fun ⦃_⦄ G ↦ F₀.Free G)
    (fun _ _ _ _ e ↦ (free_congr .refl e).mp)
  have hMon : P.IsMonotone := fun _ _ _ _ _ _ hsub hG hf ↦ hG (hf.trans hsub)
  have hF₀_chi : F₀.chromaticNumber = (3 : ℕ∞) :=
    chromaticNumber_completeEquipartiteGraph_eq (by omega)
  have hF₀_sig : minColorClassCard F₀ = 2 :=
    minColorClassCard_completeEquipartiteGraph (by omega) (by omega)
  have hSk : P.IsSuitableAt 3 := by
    refine ⟨by omega, eventually_atTop.mpr ⟨0, fun n _ V _ G hG ↦ ?_⟩,
      eventually_atTop.mpr ⟨6, fun n hn V _ G hG hsub ↦ ?_⟩⟩
    · obtain ⟨Vp, _, _, ⟨iso⟩⟩ := hG
      have hcol : G.Colorable 2 :=
        by simpa using (completeMultipartiteGraph.colorable Vp).of_hom iso.toHom
      have hnotcol : ¬ F₀.Colorable 2 := by
        rw [← chromaticNumber_le_iff_colorable, hF₀_chi]; decide
      exact free_of_colorable hnotcol hcol
    · have hmin : IsCompleteMultipartiteWithMinPart 3 2 (turanGraph n 3) :=
        isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn
      exact hG ((completeEquipartiteGraph_isContained_of_minPart hmin).trans hsub)
  have hSuit : P.IsSuitable := Or.inr ⟨3, hSk⟩
  have hChi : P.abstractChromaticNumber = 3 := hSk.abstractChromaticNumber_eq
  have hSig2 : P.sigma 3 = 2 := by
    have hub : P.sigma 3 ≤ 2 := by
      rw [GraphPartition.sigma_def, ← hF₀_sig]
      exact Nat.sInf_le ⟨_, inferInstance, F₀,
        isCompleteMultipartiteWithParts_completeEquipartiteGraph 3 2,
        hF₀_chi, fun _ _ _ hG ↦ hG, rfl⟩
    refine le_antisymm hub ?_
    rw [hMon.sigma_eq_familySigma hSk, familySigma_def]
    refine le_csInf ⟨2, _, inferInstance, F₀,
      (P.forbidden_iff F₀).mpr (fun h ↦ h (.refl F₀)), hF₀_chi, hF₀_sig.symm⟩ ?_
    rintro _ ⟨W, _, H, hH_forb, hH_chi, rfl⟩
    have hsub : F₀ ⊑ H := by
      by_contra hfree
      exact (P.forbidden_iff H).mp hH_forb hfree
    have hle := minColorClassCard_mono_of_isContained (k := 3) (by decide) hsub hF₀_chi hH_chi
    exact hF₀_sig ▸ hle
  have hWrt : sigmaCounterexampleParam.IsStronglyESSSigmaWrt 3 P :=
    isStronglyESSSigma_sigmaCounterexampleParam.wrt_of_isMonotone_of_sigma_le_two (by omega)
      hMon hSuit hChi hSig2.le
  refine ⟨sigmaCounterexampleParam, P, isStronglyESSSigma_sigmaCounterexampleParam,
    hMon, hSuit, hChi, hSig2, hWrt, fun hlit ↦ ?_⟩
  rw [GraphParameter.isStronglyESSSigmaWrt_def, hSig2, show 3 - 1 = 2 by rfl,
    show 2 - 1 = 1 by rfl] at hWrt
  obtain ⟨n, hn7, hn_wrt, hn_lit⟩ := ((eventually_ge_atTop 7).and (hWrt.and hlit)).exists
  rw [show 3 - 1 = 2 by rfl, ← apexTuranGraph_zero n 2,
    sigmaCounterexampleParam_apexTuranGraph (by omega)] at hn_lit
  rw [sigmaCounterexampleParam_apexTuranGraph (by omega)] at hn_wrt
  norm_num at hn_lit hn_wrt
  linarith

end SigmaTransfer

/-! ### 3. Rainbow Turán Suitability, Abstract Chromatic Number, and Sigma -/

section RainbowSigma

private lemma unbalancedMultipartiteGraph_isContained_completeEquipartiteGraph {k t m : ℕ}
    (htm : t ≤ m) :
    unbalancedMultipartiteGraph k t m ⊑ completeEquipartiteGraph k m := by
  refine ⟨⟨⟨fun x ↦ (x.1, Fin.castLE (by split_ifs <;> [exact htm; exact le_rfl]) x.2),
    fun {a b} hab ↦ hab⟩, fun a b heq ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
  dsimp only at h1; subst h1
  exact congrArg (Sigma.mk i) (Fin.castLE_injective _ h2)

/-- For any finite nonempty graph `F` with `F.chromaticNumber = k`, the rainbow Turán partition
`rainbowPartition F` satisfies `(rainbowPartition F).IsSuitableAt k`. -/
theorem isSuitableAt_rainbowPartition {W : Type*} [Finite W] [Nonempty W]
    (F : SimpleGraph W) {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    (rainbowPartition F).IsSuitableAt k := by
  have := Fintype.ofFinite W
  have hk : 1 ≤ k := by
    have hpos : (0 : ℕ∞) < F.chromaticNumber := F.colorable_of_fintype.chromaticNumber_pos
    rw [hχ] at hpos; exact_mod_cast hpos
  let t : ℕ := minColorClassCard F
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (eventually_hasRainbowCopy_unbalancedMultipartiteGraph F hχ (t := t) rfl)
  let m : ℕ := max n₀ t
  refine ⟨hk, eventually_atTop.mpr ⟨0, fun n _ V _ G hG ↦ ?_⟩,
    eventually_atTop.mpr ⟨k * m, fun n hn V _ G hG hsub ↦ ?_⟩⟩
  · obtain ⟨Vp, _, _, ⟨iso⟩⟩ := hG
    have hcol : G.Colorable (k - 1) :=
      by simpa using (completeMultipartiteGraph.colorable Vp).of_hom iso.toHom
    have hnotcol : ¬ F.Colorable (k - 1) := by
      rw [← chromaticNumber_le_iff_colorable, hχ]
      intro hle; exact absurd (Nat.cast_le.mp hle) (by omega)
    exact admitsRainbowFreeProperEdgeColoring_of_free (free_of_colorable hnotcol hcol)
  · have hmin : IsCompleteMultipartiteWithMinPart k m (turanGraph n k) :=
      isCompleteMultipartiteWithMinPart_turanGraph hk hn
    have hU_sub : unbalancedMultipartiteGraph k t m ⊑ G :=
      ((unbalancedMultipartiteGraph_isContained_completeEquipartiteGraph
        (le_max_right n₀ t)).trans (completeEquipartiteGraph_isContained_of_minPart hmin)).trans
        hsub
    obtain ⟨α, c, hc_prop, hc_nr⟩ := (isMonotone_rainbowPartition F) hU_sub hG
    exact hc_nr (hn₀ m (le_max_left n₀ t) c hc_prop)

/-- For any finite nonempty graph `F`, `rainbowPartition F` is Turán-suitable. -/
theorem isSuitable_rainbowPartition {W : Type*} [Finite W] [Nonempty W]
    (F : SimpleGraph W) : (rainbowPartition F).IsSuitable := by
  have := Fintype.ofFinite W
  have hne : F.chromaticNumber ≠ ⊤ :=
    (F.colorable_of_fintype.chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne
  exact Or.inr ⟨F.chromaticNumber.toNat,
    isSuitableAt_rainbowPartition F (ENat.natCast_toNat hne).symm⟩

/-- For any finite nonempty graph `F` with `F.chromaticNumber = k`, the abstract chromatic number
of `rainbowPartition F` equals `k`. -/
theorem abstractChromaticNumber_rainbowPartition {W : Type*} [Finite W] [Nonempty W]
    (F : SimpleGraph W) {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    (rainbowPartition F).abstractChromaticNumber = (k : ℕ∞) :=
  (isSuitableAt_rainbowPartition F hχ).abstractChromaticNumber_eq

/-- **Section 3 Rainbow Sigma Theorem (`main.tex` lines 287–295)**: for any finite nonempty graph
`F` with `F.chromaticNumber = k`, `(rainbowPartition F).sigma k = minColorClassCard F`. -/
theorem sigma_rainbowPartition {W : Type*} [Fintype W] [Nonempty W]
    (F : SimpleGraph W) {k : ℕ} (hχ : F.chromaticNumber = (k : ℕ∞)) :
    (rainbowPartition F).sigma k = minColorClassCard F := by
  have hSk := isSuitableAt_rainbowPartition F hχ
  rw [(isMonotone_rainbowPartition F).sigma_eq_familySigma hSk]
  let t : ℕ := minColorClassCard F
  have ht : 1 ≤ t := one_le_minColorClassCard F
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (eventually_hasRainbowCopy_unbalancedMultipartiteGraph F hχ (t := t) rfl)
  let m : ℕ := max n₀ t
  have hm_pos : 1 ≤ m := ht.trans (le_max_right n₀ t)
  let U := unbalancedMultipartiteGraph k t m
  have hU_forb : (rainbowPartition F).forbidden U := by
    rw [GraphPartition.forbidden_iff_not_allowed, rainbowPartition_allowed]
    rintro ⟨α, c, hc_prop, hc_nr⟩
    exact hc_nr (hn₀ m (le_max_left n₀ t) c hc_prop)
  have hU_chi : U.chromaticNumber = (k : ℕ∞) :=
    chromaticNumber_unbalancedMultipartiteGraph ht (Or.inr hm_pos)
  have hU_sig : minColorClassCard U = t :=
    minColorClassCard_unbalancedMultipartiteGraph hSk.1 ht (le_max_right n₀ t)
  have hub : familySigma (rainbowPartition F).forbidden k ≤ t := by
    rw [familySigma_def, ← hU_sig]
    exact Nat.sInf_le ⟨_, inferInstance, U, hU_forb, hU_chi, rfl⟩
  refine le_antisymm hub ?_
  rw [familySigma_def]
  refine le_csInf ⟨t, _, inferInstance, U, hU_forb, hU_chi, hU_sig.symm⟩ ?_
  rintro _ ⟨V, _, H, hH_forb, hH_chi, rfl⟩
  have hFH : F ⊑ H := by
    by_contra hfree
    exact (GraphPartition.forbidden_iff_not_allowed _ _).mp hH_forb
      (admitsRainbowFreeProperEdgeColoring_of_free hfree)
  exact minColorClassCard_mono_of_isContained hSk.1 hFH hχ hH_chi

/-- Concrete witness on `K_3`: `(rainbowPartition (⊤ : SimpleGraph (Fin 3)))` has abstract
chromatic number `3` and `sigma 3 = 1`. -/
theorem abstractChromaticNumber_rainbowPartition_top_fin_three :
    (rainbowPartition (⊤ : SimpleGraph (Fin 3))).abstractChromaticNumber = 3 ∧
      (rainbowPartition (⊤ : SimpleGraph (Fin 3))).sigma 3 = 1 :=
  ⟨abstractChromaticNumber_rainbowPartition (⊤ : SimpleGraph (Fin 3)) (by simp),
    (sigma_rainbowPartition (⊤ : SimpleGraph (Fin 3)) (by simp)).trans
      (minColorClassCard_top_fin (by omega))⟩

/-- Concrete witness on `completeEquipartiteGraph 3 2` (`K_{2, 2, 2}`):
`(rainbowPartition (completeEquipartiteGraph 3 2)).sigma 3 = 2`. -/
theorem sigma_rainbowPartition_completeEquipartiteGraph_three_two :
    (rainbowPartition (completeEquipartiteGraph 3 2)).sigma 3 = 2 := by
  have hχ : (completeEquipartiteGraph 3 2).chromaticNumber = (3 : ℕ∞) :=
    chromaticNumber_completeEquipartiteGraph_eq (by omega)
  exact (sigma_rainbowPartition (completeEquipartiteGraph 3 2) hχ).trans
    (minColorClassCard_completeEquipartiteGraph (by omega) (by omega))

end RainbowSigma

end Papers.arxiv_2410_09617
