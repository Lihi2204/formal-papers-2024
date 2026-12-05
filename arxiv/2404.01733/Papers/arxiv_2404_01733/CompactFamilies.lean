module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2404_01733.AntiCompactness
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Compact Families: $\mathrm{FIN}([\Omega]^{\le 1}) \simeq \ell_\infty$, Schreier, and Products

This module formalizes Section 4.A (`\subsection{Compact families}`,
`ZOO-fin.tex:454–473`) of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under
standard Lean axioms:

1. **Classical $\ell_\infty$ identification (`ZOO-fin.tex:455`)**:
   - `FinSpace.atMostOneEquivLpTop`: $\mathrm{FIN}([\Omega]^{\le 1}) \simeq_{\mathrm{isom}}
     \ell^\infty(\Omega, \mathbb{R})$ (complementing `CombSpace.atMostOneEquivZeroAtInfty` in
     `Basic.lean`).
2. **Example 4.1 — Transfinite Schreier families (`\label{exa-Schreier}`, `ZOO-fin.tex:460–464`)**:
   - Classical Schreier family $\mathcal{S}_1$ (`schreierOne`) and second Schreier family
     $\mathcal{S}_2$ (`schreierTwo`) on $0$-indexed $\mathbb{N}$ (matching $1$-indexed
     $\mathbb{N}_{\ge 1}$ via $k \leftrightarrow k + 1$ and Example 4.10 on `ZOO-fin.tex:553`);
   - Schreier convolution step `schreierStep` and diagonal limit `schreierDiag`, preserving
     `IsFHC` and `IsCantorCompact`;
   - Fundamental sequences `schreierFundSeq` (`strictMono_schreierFundSeq`,
     `cofinal_schreierFundSeq`, `iSup_schreierFundSeq_eq`) and transfinite Schreier hierarchy
     `schreierOrdinal α hα` strictly for countable ordinals $\alpha < \omega_1$, with
     $\mathcal{S}_0 = [\mathbb{N}]^{\le 1}$, $\mathcal{S}_1 = \mathrm{schreierOne}$,
     $\mathcal{S}_2 = \mathrm{schreierTwo}$, and compactness `isCantorCompact_schreierOrdinal`;
   - Off-by-one verification (`not_isCover_literal_schreierTwo_pos`): the literal strict inequality
     $\{n\} < E_1$ printed in `ZOO-fin.tex:462` leaves $1 \in \mathbb{N}_{\ge 1}$ uncovered, whereas
     the standard Alspach–Argyros condition $n \le \min(E_1)$ (used by the authors themselves in
     Example 4.10, `ZOO-fin.tex:553`) makes $\mathcal{S}_2 \in \mathrm{FHC}$ compact.
3. **Example 4.2 — $c_0$- and $\ell_\infty$-products (`\label{exa-c_0-product}`,
   `ZOO-fin.tex:469–472`)**:
   - Disjoint-block union family `disjointUnionFamily V 𝒬` ($\mathcal{Q} = \bigcup_n
     \mathcal{Q}_n$), compactness equivalence `isCantorCompact_disjointUnionFamily_iff`, and
     finite-block compactness `isCantorCompact_disjointUnionFamily_of_finite`;
   - Exact linear isometric equivalences
     $X_{\mathcal{Q}} \simeq_{\mathrm{isom}} (\bigoplus_n X_{\mathcal{Q}_n})_{c_0}$
     (`CombSpace.disjointUnionEquivC0DirectSum`) and
     $\mathrm{FIN}(\mathcal{Q}) \simeq_{\mathrm{isom}} (\prod_n \mathrm{FIN}(\mathcal{Q}_n))_\infty$
     (`FinSpace.disjointUnionEquivLpTop`), plus specialization to finite blocks
     (`FinSpace.disjointUnionEquivLpTopCombSpace`).

## Main declarations

- `Papers.arxiv_2404_01733.FinSpace.atMostOneEquivLpTop`
- `Papers.arxiv_2404_01733.schreierOne`, `Papers.arxiv_2404_01733.schreierTwo`,
  `Papers.arxiv_2404_01733.schreierStep`, `Papers.arxiv_2404_01733.schreierDiag`,
  `Papers.arxiv_2404_01733.schreierFundSeq`, `Papers.arxiv_2404_01733.schreierOrdinal`,
  `Papers.arxiv_2404_01733.isCantorCompact_schreierOrdinal`
- `Papers.arxiv_2404_01733.disjointUnionFamily`,
  `Papers.arxiv_2404_01733.isCantorCompact_disjointUnionFamily_of_finite`,
  `Papers.arxiv_2404_01733.CombSpace.disjointUnionEquivC0DirectSum`,
  `Papers.arxiv_2404_01733.FinSpace.disjointUnionEquivLpTop`,
  `Papers.arxiv_2404_01733.FinSpace.disjointUnionEquivLpTopCombSpace`

## Source correspondence

- `ZOO-fin.tex`, lines 454–473 (`arXiv:2404.01733`).

## Source notes

- **Example 4.1 (`ZOO-fin.tex:462`)**: The displayed formula for $\mathcal{S}_2$ writes
  $\{n\} < E_1 < \dots < E_n$ ($n < \min(E_1)$ on $1$-indexed $\mathbb{N}_{\ge 1}$), which leaves
  $1$ uncovered even for $n = 1$ (`not_isCover_literal_schreierTwo_pos`); the standard condition
  $n \le \min(E_1)$ (used in Example 4.10 on `ZOO-fin.tex:553` and translated to $m \le \min(E_0)$
  for $m + 1$ blocks on $0$-indexed $\mathbb{N}$) gives $\mathcal{S}_1 \subseteq \mathcal{S}_2 \in
  \mathrm{FHC}(\mathbb{N})$ (`instIsFHCSchreierTwo`, `isCantorCompact_schreierTwo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Order Set Topology
open scoped BigOperators Cardinal ENNReal NNReal Ordinal lp ZeroAtInfty

/-! ### 1. Classical identification $\mathrm{FIN}([\Omega]^{\le 1}) \simeq \ell_\infty(\Omega)$ -/

section AtMostOneFinSpace

/-- Extended combinatorial norm under $[\Omega]^{\le 1}$ equals the supremum of coordinate
magnitudes (`ZOO-fin.tex:455`). -/
theorem combENorm_atMostSubsets_one {Ω : Type*} (x : Ω → ℝ) :
    combENorm (atMostSubsets Ω 1) x = ⨆ k : Ω, ENNReal.ofReal |x k| := by
  classical
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ (mem_atMostSubsets_iff.mp hF).1)]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup_le fun k ↦ ?_)
  · have hle1 : F.card ≤ 1 := by
      simpa [Set.ncard_coe_finset] using (mem_atMostSubsets_iff.mp hF).2
    rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hFa : F = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun b hb ↦ Finset.card_le_one.mp hle1 b hb a ha⟩
      subst hFa
      simpa using le_iSup (fun k : Ω ↦ ENNReal.ofReal |x k|) a
  · have hmem : (({k} : Finset Ω) : Set Ω) ∈ atMostSubsets Ω 1 :=
      mem_atMostSubsets_iff.mpr ⟨Finset.finite_toSet _, by simp⟩
    calc ENNReal.ofReal |x k|
        = ENNReal.ofReal (∑ j ∈ ({k} : Finset Ω), |x j|) := by simp
      _ ≤ ⨆ (F : Finset Ω) (_ : (F : Set Ω) ∈ atMostSubsets Ω 1),
            ENNReal.ofReal (∑ j ∈ F, |x j|) := le_iSup₂_of_le ({k} : Finset Ω) hmem le_rfl

/-- **Classical identification $\mathrm{FIN}([\Omega]^{\le 1}) \simeq_{\mathrm{isom}}
\ell^\infty(\Omega, \mathbb{R})$ (`ZOO-fin.tex:455`)**. -/
def FinSpace.atMostOneEquivLpTop (Ω : Type*) :
    FinSpace (atMostSubsets Ω 1) ≃ₗᵢ[ℝ] lp (fun _ : Ω ↦ ℝ) ⊤ where
  toFun x := ⟨(x : Ω → ℝ), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨k, rfl⟩
    simpa [Real.norm_eq_abs] using FinSpace.abs_apply_le_norm x k⟩⟩
  invFun y := ⟨(y : Ω → ℝ), by
    rw [isFinMem_iff, combENorm_atMostSubsets_one]
    refine lt_of_le_of_lt
      (iSup_le (a := ENNReal.ofReal ‖y‖) fun k ↦ ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_lt_top (r := ‖y‖))
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y k⟩
  left_inv x := by ext k; rfl
  right_inv y := by ext k; rfl
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' x := by
    let y : lp (fun _ : Ω ↦ ℝ) ⊤ := ⟨(x : Ω → ℝ), memℓp_infty ⟨‖x‖, by
      rintro _ ⟨k, rfl⟩
      simpa [Real.norm_eq_abs] using FinSpace.abs_apply_le_norm x k⟩⟩
    change ‖y‖ = ‖x‖
    refine le_antisymm ?_ ?_
    · exact lp.norm_le_of_forall_le (norm_nonneg x) fun k ↦ by
        simpa [y, Real.norm_eq_abs] using FinSpace.abs_apply_le_norm x k
    · rw [FinSpace.norm_le_iff (norm_nonneg y), combENorm_atMostSubsets_one]
      refine iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
      simpa [y, Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero y k

end AtMostOneFinSpace

/-! ### 2. Example 4.1: Schreier families $\mathcal{S}_0, \mathcal{S}_1, \mathcal{S}_2$ and
$\mathcal{S}_\alpha$ -/

section SchreierHierarchy

/-- The classical **Schreier family** $\mathcal{S}_1 = \{\emptyset\} \cup
\{F \in [\mathbb{N}]^{<\infty} : F \ne \emptyset,\; |F| \le \min(F) + 1\}$ on $0$-indexed
$\mathbb{N}$ (corresponding to $|F| \le \min(F)$ on $1$-indexed $\mathbb{N}_{\ge 1}$ via
$k \leftrightarrow k + 1$, `ZOO-fin.tex:461`). -/
def schreierOne : Set (Set ℕ) :=
  {F ∈ finiteSubsets ℕ | ∀ k ∈ F, F.ncard ≤ k + 1}

theorem schreierOne_def :
    schreierOne = {F ∈ finiteSubsets ℕ | ∀ k ∈ F, F.ncard ≤ k + 1} := by rfl

instance instIsFHCSchreierOne : IsFHC schreierOne where
  subset_mem E C hEC hC := by
    rw [schreierOne_def] at hC ⊢
    rcases hC with ⟨hfin, hbd⟩
    have hCfin : C.Finite := mem_finiteSubsets_iff.mp hfin
    exact ⟨mem_finiteSubsets_iff.mpr (hCfin.subset hEC),
      fun k hkE ↦ (ncard_le_ncard hEC hCfin).trans (hbd k (hEC hkE))⟩
  covers k := ⟨{k}, ⟨mem_finiteSubsets_iff.mpr (finite_singleton k),
    fun j hj ↦ by rw [ncard_singleton]; omega⟩, mem_singleton k⟩
  empty_mem := ⟨mem_finiteSubsets_iff.mpr finite_empty, fun _ h ↦ False.elim h⟩
  finite _ hF := mem_finiteSubsets_iff.mp hF.1

/-- $\mathcal{S}_1$ is compact in $2^{\mathbb{N}}$ (`ZOO-fin.tex:463`). -/
theorem isCantorCompact_schreierOne : IsCantorCompact schreierOne := by
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  intro A hAcl
  rw [mem_finiteSubsets_iff]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
  · exact finite_empty
  · by_contra hAinf
    have hinf : A.Infinite := hAinf
    obtain ⟨E, hEA, hEcard⟩ := hinf.exists_subset_card_eq (a + 2)
    have hmem : ((insert a E : Finset ℕ) : Set ℕ) ∈ schreierOne :=
      (mem_cantorClosure_iff_forall_finite_subset.mp hAcl)
        ((insert a E : Finset ℕ) : Set ℕ)
        (by
          intro k hk
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hk) with rfl | hkE
          · exact haA
          · exact hEA hkE)
        (Finset.finite_toSet _)
    have hle := hmem.2 a (Finset.mem_coe.mpr (Finset.mem_insert_self a E))
    rw [Set.ncard_coe_finset] at hle
    have hge : a + 2 ≤ (insert a E).card := by
      rw [← hEcard]; exact Finset.card_le_card (Finset.subset_insert a E)
    omega

/-- **Schreier convolution step** (`ZOO-fin.tex:462`, Alspach–Argyros): $F \in
\mathrm{schreierStep}(\mathcal{G})$ iff $F = \emptyset$ or $F = \bigcup_{i=0}^m E_i$ for
$m + 1$ nonempty successive sets $E_0 < E_1 < \dots < E_m$ in $\mathcal{G}$ with $m \le \min(E_0)$
(matching $1 \le k \le \min_1(E_1)$ under $0$-to-$1$ indexing). -/
def schreierStep (𝒢 : Set (Set ℕ)) : Set (Set ℕ) :=
  {F : Set ℕ | F = ∅ ∨ ∃ (m : ℕ) (E : Fin (m + 1) → Set ℕ),
    (∀ i, E i ∈ 𝒢 ∧ (E i).Nonempty) ∧
    (∀ i j : Fin (m + 1), i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b) ∧
    (∀ a ∈ E 0, m ≤ a) ∧ F = ⋃ i, E i}

theorem schreierStep_def (𝒢 : Set (Set ℕ)) :
    schreierStep 𝒢 = {F : Set ℕ | F = ∅ ∨ ∃ (m : ℕ) (E : Fin (m + 1) → Set ℕ),
      (∀ i, E i ∈ 𝒢 ∧ (E i).Nonempty) ∧
      (∀ i j : Fin (m + 1), i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b) ∧
      (∀ a ∈ E 0, m ≤ a) ∧ F = ⋃ i, E i} := by rfl

theorem subset_schreierStep (𝒢 : Set (Set ℕ)) : 𝒢 ⊆ schreierStep 𝒢 := fun F hF ↦ by
  rw [schreierStep_def]
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ⟨0, fun _ ↦ F, fun _ ↦ ⟨hF, hne⟩, fun i j hij ↦ by omega,
      fun _ _ ↦ Nat.zero_le _, ?_⟩
    ext k; simp

/-- $\mathrm{schreierStep}([\mathbb{N}]^{\le 1}) = \mathcal{S}_1$ (`ZOO-fin.tex:461`). -/
theorem schreierStep_atMostSubsets_one_eq_schreierOne :
    schreierStep (atMostSubsets ℕ 1) = schreierOne := by
  classical
  ext F
  rw [schreierStep_def, schreierOne_def]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨m, E, hE, hsucc, hmin, rfl⟩)
    · exact ⟨mem_finiteSubsets_iff.mpr finite_empty, fun _ h ↦ False.elim h⟩
    · choose el hel using fun i ↦ (hE i).2
      have hE_eq (i : Fin (m + 1)) : E i = {el i} := by
        rcases mem_atMostSubsets_iff.mp (hE i).1 with ⟨hfin, hle1⟩
        refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_)
          (singleton_subset_iff.mpr (hel i))
        by_contra hne
        have hsub : ({x, el i} : Set ℕ) ⊆ E i :=
          insert_subset hx (singleton_subset_iff.mpr (hel i))
        have h2 : 2 ≤ (E i).ncard := by
          have hc : ({x, el i} : Set ℕ).ncard = 2 := ncard_pair hne
          exact hc ▸ ncard_le_ncard hsub hfin
        omega
      have hmono : StrictMono el := fun i j hij ↦ hsucc i j hij (el i) (hel i) (el j) (hel j)
      have hunion_eq : (⋃ i, E i) = ((Finset.univ.image el : Finset ℕ) : Set ℕ) := by
        ext k; simp [hE_eq, eq_comm]
      rw [hunion_eq]
      refine ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _), fun k hk ↦ ?_⟩
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hk) with ⟨i, -, rfl⟩
      have h0 : m ≤ el 0 := hmin (el 0) (hel 0)
      have hi : el 0 ≤ el i := hmono.monotone (Fin.zero_le i)
      omega
  · rintro ⟨hfin, hbd⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · have hFfin : F.Finite := mem_finiteSubsets_iff.mp hfin
      let S : Finset ℕ := hFfin.toFinset
      have hSne : S.Nonempty := by rwa [← Finset.coe_nonempty, hFfin.coe_toFinset]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hSne.card_pos.ne'
      let iso := S.orderIsoOfFin hm
      refine Or.inr ⟨m, fun i ↦ {(iso i).1}, fun i ↦ ⟨mem_atMostSubsets_iff.mpr
        ⟨finite_singleton _, by simp⟩, singleton_nonempty _⟩, ?_, ?_, ?_⟩
      · intro i j hij a ha b hb
        rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
        exact iso.strictMono hij
      · intro a ha
        rw [mem_singleton_iff.mp ha]
        have hmemF : (iso 0).1 ∈ F := hFfin.mem_toFinset.mp (iso 0).2
        have hle := hbd (iso 0).1 hmemF
        have hncard : F.ncard = m + 1 := by
          rw [← hFfin.coe_toFinset, Set.ncard_coe_finset, hm]
        omega
      · ext k
        simp only [mem_iUnion, mem_singleton_iff]
        refine ⟨fun hkF ↦ ?_, fun ⟨i, hik⟩ ↦ hik ▸ hFfin.mem_toFinset.mp (iso i).2⟩
        let z : S := ⟨k, hFfin.mem_toFinset.mpr hkF⟩
        exact ⟨iso.symm z, congrArg Subtype.val (iso.apply_symm_apply z).symm⟩

instance instIsFHCSchreierStep (𝒢 : Set (Set ℕ)) [IsFHC 𝒢] : IsFHC (schreierStep 𝒢) where
  subset_mem D F hDF hF := by
    classical
    rw [schreierStep_def] at hF ⊢
    rcases D.eq_empty_or_nonempty with rfl | hDne
    · exact Or.inl rfl
    rcases hF with rfl | ⟨m, E, hE, hsucc, hmin, rfl⟩
    · exact False.elim (hDne.ne_empty (subset_empty_iff.mp hDF))
    · let idxSet : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ (D ∩ E i).Nonempty
      have hidx_ne : idxSet.Nonempty := by
        obtain ⟨x, hxD⟩ := hDne
        rcases mem_iUnion.mp (hDF hxD) with ⟨i, hxi⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxD, hxi⟩⟩⟩
      obtain ⟨r, hr⟩ : ∃ r : ℕ, idxSet.card = r + 1 :=
        Nat.exists_eq_succ_of_ne_zero hidx_ne.card_pos.ne'
      let iso := idxSet.orderIsoOfFin hr
      refine Or.inr ⟨r, fun j ↦ D ∩ E (iso j).1, fun j ↦ ⟨IsHereditary.subset_mem
        inter_subset_right (hE (iso j).1).1, (Finset.mem_filter.mp (iso j).2).2⟩, ?_, ?_, ?_⟩
      · intro j₁ j₂ hj a ha b hb
        exact hsucc _ _ (iso.strictMono hj) a ha.2 b hb.2
      · intro a ha
        have hrm : r ≤ m := by
          have hc : idxSet.card ≤ m + 1 := idxSet.card_le_univ.trans_eq (Finset.card_fin _)
          omega
        rcases eq_or_ne (iso 0).1 0 with h0 | hpos
        · exact hrm.trans (hmin a (h0 ▸ ha.2))
        · obtain ⟨a₀, ha₀⟩ := (hE 0).2
          have hlt : a₀ < a :=
            hsucc 0 (iso 0).1 (Fin.pos_iff_ne_zero.mpr hpos) a₀ ha₀ a ha.2
          have hm0 : m ≤ a₀ := hmin a₀ ha₀
          omega
      · ext k
        simp only [mem_iUnion, mem_inter_iff]
        refine ⟨fun hkD ↦ ?_, fun ⟨j, hkD, _⟩ ↦ hkD⟩
        rcases mem_iUnion.mp (hDF hkD) with ⟨i, hki⟩
        have hi : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨k, hkD, hki⟩⟩
        let z : idxSet := ⟨i, hi⟩
        refine ⟨iso.symm z, hkD, ?_⟩
        have heq : (iso (iso.symm z)).1 = i := congrArg Subtype.val (iso.apply_symm_apply z)
        rwa [heq]
  covers k := ⟨{k}, subset_schreierStep 𝒢 (IsFHC.singleton_mem 𝒢 k), mem_singleton k⟩
  empty_mem := Or.inl rfl
  finite F hF := by
    rcases hF with rfl | ⟨m, E, hE, -, -, rfl⟩
    · exact finite_empty
    · exact finite_iUnion fun i ↦ IsFHC.finite (hE i).1

/-- If $\mathcal{G} \in \mathrm{FHC}(\mathbb{N})$ is compact, then
$\mathrm{schreierStep}(\mathcal{G})$ is also compact (`ZOO-fin.tex:463`). -/
theorem IsCantorCompact.schreierStep {𝒢 : Set (Set ℕ)} [IsFHC 𝒢] (hcomp : IsCantorCompact 𝒢) :
    IsCantorCompact (Papers.arxiv_2404_01733.schreierStep 𝒢) := by
  classical
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  intro A hAcl
  rw [mem_finiteSubsets_iff]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact finite_empty
  · by_contra hAinf
    let a₀ : ℕ := Nat.find hAne
    have ha₀_mem : a₀ ∈ A := Nat.find_spec hAne
    have ha₀_min : ∀ x ∈ A, a₀ ≤ x := fun x hx ↦ Nat.find_min' hAne hx
    let K : ℕ := a₀ + 1
    let fn (n : ℕ) : Set ℕ := insert a₀ (A ∩ {k : ℕ | k ≤ n})
    have hfn_mem (n : ℕ) : fn n ∈ Papers.arxiv_2404_01733.schreierStep 𝒢 :=
      (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) (fn n)
        (insert_subset ha₀_mem inter_subset_left)
        (((finite_le_nat n).subset inter_subset_right).insert a₀)
    have hex_tuple (n : ℕ) : ∃ B : Fin K → Set ℕ,
        (∀ j, B j ∈ 𝒢) ∧ fn n = ⋃ j, B j := by
      rcases hfn_mem n with hempty | ⟨m, E, hE, hsucc, hmin, heq⟩
      · exact False.elim ((insert_nonempty _ _).ne_empty hempty)
      · have ha₀_in : a₀ ∈ ⋃ i, E i := heq ▸ mem_insert a₀ _
        rcases mem_iUnion.mp ha₀_in with ⟨i₀, ha₀_i₀⟩
        have hm_le : m ≤ a₀ := by
          rcases eq_or_ne i₀ 0 with rfl | hne
          · exact hmin a₀ ha₀_i₀
          · exfalso
            obtain ⟨b, hb⟩ := (hE 0).2
            have hbA : b ∈ A := by
              have hbfn : b ∈ fn n := heq.symm ▸ mem_iUnion.mpr ⟨0, hb⟩
              rcases mem_insert_iff.mp hbfn with rfl | hb'
              · exact ha₀_mem
              · exact hb'.1
            have hlt : b < a₀ := hsucc 0 i₀ (Fin.pos_iff_ne_zero.mpr hne) b hb a₀ ha₀_i₀
            exact not_le.mpr hlt (ha₀_min b hbA)
        refine ⟨fun j : Fin K ↦ if h : j.1 < m + 1 then E ⟨j.1, h⟩ else ∅, fun j ↦ ?_, ?_⟩
        · by_cases h : j.1 < m + 1
          · simp [h, (hE ⟨j.1, h⟩).1]
          · simp [h, IsFHC.empty_mem (ℱ := 𝒢)]
        · ext x
          rw [heq]
          simp only [mem_iUnion]
          refine ⟨fun ⟨i, hxi⟩ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hm_le)⟩, ?_⟩,
            fun ⟨j, hxj⟩ ↦ ?_⟩
          · simp [i.2, hxi]
          · by_cases h : j.1 < m + 1
            · simp only [h, ↓reduceDIte] at hxj
              exact ⟨⟨j.1, h⟩, hxj⟩
            · simp [h] at hxj
    choose B hB_mem hB_union using hex_tuple
    let P : Set (Fin K → (ℕ → Bool)) := Set.pi univ fun _ ↦ setToCantor '' 𝒢
    have hP_comp : IsCompact P := isCompact_univ_pi fun _ ↦ isCantorCompact_iff.mp hcomp
    have hseq_in (n : ℕ) : (fun j : Fin K ↦ setToCantor (B n j)) ∈ P :=
      fun j _ ↦ mem_image_of_mem _ (hB_mem n j)
    obtain ⟨L, hLP, φ, hφ_mono, htend⟩ := hP_comp.isSeqCompact hseq_in
    choose C hC_mem hC_eq using fun j : Fin K ↦ hLP j (mem_univ j)
    have hA_eq : A = ⋃ j : Fin K, C j := by
      ext k
      simp only [mem_iUnion]
      refine ⟨fun hkA ↦ ?_, fun ⟨j, hkCj⟩ ↦ ?_⟩
      · have hev_j (j : Fin K) :
            ∀ᶠ r in atTop, setToCantor (B (φ r) j) k = setToCantor (C j) k := by
          have ht := ((continuous_apply k).comp (continuous_apply j)).tendsto L |>.comp htend
          rw [nhds_discrete, tendsto_pure] at ht
          filter_upwards [ht] with r hr
          exact hr.trans (congrFun (hC_eq j).symm k)
        have hall := (Filter.eventually_all.mpr hev_j).and (eventually_ge_atTop k)
        obtain ⟨r, hr_eq, hr_ge⟩ := hall.exists
        have hk_fn : k ∈ fn (φ r) := mem_insert_of_mem a₀ ⟨hkA, hr_ge.trans (hφ_mono.id_le r)⟩
        rw [hB_union (φ r)] at hk_fn
        rcases mem_iUnion.mp hk_fn with ⟨j, hkj⟩
        refine ⟨j, (setToCantor_apply_eq_true_iff (C j) k).mp ?_⟩
        rw [← hr_eq j]
        exact (setToCantor_apply_eq_true_iff (B (φ r) j) k).mpr hkj
      · have hev : ∀ᶠ r in atTop, setToCantor (B (φ r) j) k = setToCantor (C j) k := by
          have ht := ((continuous_apply k).comp (continuous_apply j)).tendsto L |>.comp htend
          rw [nhds_discrete, tendsto_pure] at ht
          filter_upwards [ht] with r hr
          exact hr.trans (congrFun (hC_eq j).symm k)
        obtain ⟨r, hr⟩ := hev.exists
        have hkj : k ∈ B (φ r) j := (setToCantor_apply_eq_true_iff _ k).mp
          (hr.trans ((setToCantor_apply_eq_true_iff (C j) k).mpr hkCj))
        have hk_fn : k ∈ fn (φ r) := (hB_union (φ r)).symm ▸ mem_iUnion.mpr ⟨j, hkj⟩
        rcases mem_insert_iff.mp hk_fn with rfl | hk'
        · exact ha₀_mem
        · exact hk'.1
    have hA_fin : A.Finite := hA_eq ▸ finite_iUnion fun j ↦ IsFHC.finite (hC_mem j)
    exact hAinf hA_fin

/-- The **second Schreier family** $\mathcal{S}_2 = \mathrm{schreierStep}(\mathcal{S}_1)$
(`ZOO-fin.tex:462, 553`). -/
def schreierTwo : Set (Set ℕ) :=
  schreierStep schreierOne

theorem schreierTwo_def : schreierTwo = schreierStep schreierOne := by rfl

instance instIsFHCSchreierTwo : IsFHC schreierTwo :=
  instIsFHCSchreierStep schreierOne

theorem isCantorCompact_schreierTwo : IsCantorCompact schreierTwo :=
  isCantorCompact_schreierOne.schreierStep

/-- Off-by-one check on `ZOO-fin.tex:462`: on $1$-indexed $\mathbb{N}_+$, replacing
$n \le \min(E_1)$ with the strict inequality $\{n\} < E_1 < \dots < E_n$ omits $1$ from every
member of the family, so it fails to cover $\mathbb{N}_+$. -/
theorem not_isCover_literal_schreierTwo_pos :
    ¬ IsCover {F : Set ℕ+ | F = ∅ ∨ ∃ (n : ℕ+) (E : Fin n → Set ℕ+),
      (∀ i, (E i).Nonempty) ∧
      (∀ i j : Fin n, i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b) ∧
      (∀ a ∈ E ⟨0, n.pos⟩, n < a) ∧ F = ⋃ i, E i} := by
  intro hcov
  obtain ⟨F, hF, h1F⟩ := hcov.covers 1
  rcases hF with rfl | ⟨n, E, hne, hsucc, hlt, rfl⟩
  · exact h1F
  · rcases mem_iUnion.mp h1F with ⟨i, h1i⟩
    rcases eq_or_ne i ⟨0, n.pos⟩ with rfl | hne0
    · exact not_lt.mpr (show (1 : ℕ+) ≤ n from n.2) (hlt 1 h1i)
    · obtain ⟨a, ha⟩ := hne ⟨0, n.pos⟩
      have hpos : (⟨0, n.pos⟩ : Fin n) < i :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0))
      exact not_lt.mpr (show (1 : ℕ+) ≤ a from a.2) (hsucc ⟨0, n.pos⟩ i hpos a ha 1 h1i)

/-- **Diagonal limit of Schreier families** (`Alspach–Argyros`): $F \in \mathrm{schreierDiag}(G)$
iff $F = \emptyset$ or $F \ne \emptyset$ and $F \in G_k$ for some $k \le \min(F)$. -/
def schreierDiag (G : ℕ → Set (Set ℕ)) : Set (Set ℕ) :=
  {F : Set ℕ | F = ∅ ∨ (F.Nonempty ∧ ∃ k : ℕ, (∀ a ∈ F, k ≤ a) ∧ F ∈ G k)}

theorem schreierDiag_def (G : ℕ → Set (Set ℕ)) :
    schreierDiag G =
      {F : Set ℕ | F = ∅ ∨ (F.Nonempty ∧ ∃ k : ℕ, (∀ a ∈ F, k ≤ a) ∧ F ∈ G k)} := by rfl

instance instIsFHCSchreierDiag (G : ℕ → Set (Set ℕ)) [∀ k, IsFHC (G k)] :
    IsFHC (schreierDiag G) where
  subset_mem D F hDF hF := by
    rw [schreierDiag_def] at hF ⊢
    rcases D.eq_empty_or_nonempty with rfl | hDne
    · exact Or.inl rfl
    rcases hF with rfl | ⟨_, k, hk_le, hFG⟩
    · exact False.elim (hDne.ne_empty (subset_empty_iff.mp hDF))
    · exact Or.inr ⟨hDne, k, fun a ha ↦ hk_le a (hDF ha), IsHereditary.subset_mem hDF hFG⟩
  covers n := ⟨{n}, Or.inr ⟨singleton_nonempty n, 0, fun _ _ ↦ Nat.zero_le _,
    IsFHC.singleton_mem (G 0) n⟩, mem_singleton n⟩
  empty_mem := Or.inl rfl
  finite F hF := by
    rcases hF with rfl | ⟨_, k, -, hFG⟩
    · exact finite_empty
    · exact IsFHC.finite hFG

/-- If each $G_k \in \mathrm{FHC}(\mathbb{N})$ is compact, then $\mathrm{schreierDiag}(G)$ is
compact (`ZOO-fin.tex:463`). -/
theorem isCantorCompact_schreierDiag {G : ℕ → Set (Set ℕ)} [∀ k, IsFHC (G k)]
    (hcomp : ∀ k, IsCantorCompact (G k)) : IsCantorCompact (schreierDiag G) := by
  classical
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  intro A hAcl
  rw [mem_finiteSubsets_iff]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact finite_empty
  · by_contra hAinf
    let a₀ : ℕ := Nat.find hAne
    have ha₀_mem : a₀ ∈ A := Nat.find_spec hAne
    let 𝒰 : Set (Set ℕ) := ⋃ k ∈ Finset.range (a₀ + 1), G k
    have h𝒰_closed : IsClosed (setToCantor '' 𝒰) := by
      have himg : setToCantor '' 𝒰 = ⋃ k ∈ Finset.range (a₀ + 1), setToCantor '' G k := by
        ext y; simp [𝒰]
      rw [himg]
      exact (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦
        (isCantorCompact_iff.mp (hcomp k)).isClosed
    have hA_in_cl : setToCantor A ∈ closure (setToCantor '' 𝒰) := by
      rw [← image_setToCantor_cantorClosure, setToCantor.injective.mem_set_image]
      refine mem_cantorClosure_iff_finset.mpr fun I ↦ ?_
      let F : Set ℕ := insert a₀ (A ∩ (I : Set ℕ))
      have hF_mem : F ∈ schreierDiag G :=
        (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) F
          (insert_subset ha₀_mem inter_subset_left)
          ((I.finite_toSet.subset inter_subset_right).insert a₀)
      rcases hF_mem with hempty | ⟨-, k, hk_le, hFG⟩
      · exact False.elim ((insert_nonempty _ _).ne_empty hempty)
      · have hka₀ : k ≤ a₀ := hk_le a₀ (mem_insert a₀ _)
        refine ⟨F, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hka₀), hFG⟩,
          fun x hxI ↦ ⟨fun hxF ↦ ?_, fun hxA ↦ mem_insert_of_mem a₀ ⟨hxA, hxI⟩⟩⟩
        rcases mem_insert_iff.mp hxF with rfl | hx'
        · exact ha₀_mem
        · exact hx'.1
    rw [h𝒰_closed.closure_eq, setToCantor.injective.mem_set_image] at hA_in_cl
    rcases mem_iUnion₂.mp hA_in_cl with ⟨k, -, hAGk⟩
    exact hAinf (IsFHC.finite hAGk)

private def schreierFundSeqMap (α : Ordinal.{0}) (hlim : IsSuccLimit α)
    (hα : α < ω₁) : Iio (ω : Ordinal.{0}) → Iio α :=
  (Ordinal.exists_isFundamentalSeq (o := α) (a := ω)
    (by rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hlim hα, Cardinal.ord_aleph0])).choose

private theorem isFundamentalSeq_schreierFundSeqMap (α : Ordinal.{0}) (hlim : IsSuccLimit α)
    (hα : α < ω₁) : Ordinal.IsFundamentalSeq (schreierFundSeqMap α hlim hα) :=
  (Ordinal.exists_isFundamentalSeq (o := α) (a := ω)
    (by rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hlim hα, Cardinal.ord_aleph0])).choose_spec

/-- Canonical fundamental sequence $\mathbb{N} \to \{\beta // \beta < \alpha\}$ for a countable
limit ordinal $\alpha < \omega_1$, constructed via `Ordinal.exists_isFundamentalSeq`. -/
def schreierFundSeq (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) : ℕ → Iio α :=
  fun k ↦ schreierFundSeqMap α hlim hα ⟨(k : Ordinal.{0}), Ordinal.natCast_lt_omega0 k⟩

/-- `schreierFundSeq α hlim hα` is strictly increasing into `Iio α`. -/
theorem strictMono_schreierFundSeq (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    StrictMono (schreierFundSeq α hlim hα) := by
  intro m n hmn
  refine (isFundamentalSeq_schreierFundSeqMap α hlim hα).strictMono ?_
  exact Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hmn)

/-- `schreierFundSeq α hlim hα` is strictly cofinal in `α`. -/
theorem cofinal_schreierFundSeq (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ∀ γ < α, ∃ k : ℕ, γ < (schreierFundSeq α hlim hα k).1 := by
  intro γ hγ
  obtain ⟨_, ⟨c, rfl⟩, hle⟩ :=
    (isFundamentalSeq_schreierFundSeqMap α hlim hα).isCofinal_range ⟨γ, hγ⟩
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp (mem_Iio.mp c.2)
  have hlt : c < ⟨((m + 1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 (m + 1)⟩ :=
    Subtype.mk_lt_mk.mpr (lt_of_eq_of_lt hm (Nat.cast_lt.mpr (Nat.lt_succ_self m)))
  have hle' : γ ≤ (schreierFundSeqMap α hlim hα c).1 := hle
  have hlt' : (schreierFundSeqMap α hlim hα c).1 <
      (schreierFundSeq α hlim hα (m + 1)).1 :=
    (isFundamentalSeq_schreierFundSeqMap α hlim hα).strictMono hlt
  exact ⟨m + 1, hle'.trans_lt hlt'⟩

/-- The supremum of the fundamental sequence `schreierFundSeq α hlim hα` equals `α`. -/
theorem iSup_schreierFundSeq_eq (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ⨆ k : ℕ, (schreierFundSeq α hlim hα k).1 = α := by
  refine le_antisymm ?_ ?_
  · exact Ordinal.iSup_le fun k ↦ (mem_Iio.mp (schreierFundSeq α hlim hα k).2).le
  · refine le_of_forall_lt fun γ hγ ↦ ?_
    obtain ⟨k, hk⟩ := cofinal_schreierFundSeq α hlim hα γ hγ
    exact hk.trans_le (Ordinal.le_iSup (fun k : ℕ ↦ (schreierFundSeq α hlim hα k).1) k)

/-- **Transfinite Schreier hierarchy $(\mathcal{S}_\alpha)_{\alpha < \omega_1}$
(`ZOO-fin.tex:460–464`)**: defined by transfinite recursion strictly on countable ordinals
$\alpha < \omega_1$, with $\mathcal{S}_0 = [\mathbb{N}]^{\le 1}$, $\mathcal{S}_{\alpha + 1} =
\mathrm{schreierStep}(\mathcal{S}_\alpha)$, and diagonalization along `schreierFundSeq` at
countable limit ordinals. -/
def schreierOrdinal (α : Ordinal.{0}) (hα : α < ω₁) : Set (Set ℕ) :=
  Ordinal.limitRecOn (motive := fun β : Ordinal.{0} ↦ β < ω₁ → Set (Set ℕ)) α
    (fun _ ↦ atMostSubsets ℕ 1)
    (fun β rec hβ1 ↦ schreierStep (rec ((lt_add_one β).trans hβ1)))
    (fun β hlim rec hβ ↦ schreierDiag fun k ↦
      rec (schreierFundSeq β hlim hβ k).1
        (mem_Iio.mp (schreierFundSeq β hlim hβ k).2)
        ((mem_Iio.mp (schreierFundSeq β hlim hβ k).2).trans hβ))
    hα

@[simp]
theorem schreierOrdinal_zero (h0 : (0 : Ordinal.{0}) < ω₁) :
    schreierOrdinal 0 h0 = atMostSubsets ℕ 1 := by
  unfold schreierOrdinal
  rw [Ordinal.limitRecOn_zero]

theorem schreierOrdinal_add_one (α : Ordinal.{0}) (hα1 : α + 1 < ω₁) :
    schreierOrdinal (α + 1) hα1 =
      schreierStep (schreierOrdinal α ((lt_add_one α).trans hα1)) := by
  unfold schreierOrdinal
  rw [Ordinal.limitRecOn_add_one]

theorem schreierOrdinal_limit (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    schreierOrdinal α hα =
      schreierDiag fun k ↦
        schreierOrdinal (schreierFundSeq α hlim hα k).1
          ((mem_Iio.mp (schreierFundSeq α hlim hα k).2).trans hα) := by
  unfold schreierOrdinal
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]

theorem schreierOrdinal_one (h1 : (1 : Ordinal.{0}) < ω₁) :
    schreierOrdinal 1 h1 = schreierOne := by
  have h : ∀ (x : Ordinal.{0}) (hx : x < ω₁), x = 0 + 1 → schreierOrdinal x hx = schreierOne := by
    rintro x hx rfl
    rw [schreierOrdinal_add_one, schreierOrdinal_zero,
      schreierStep_atMostSubsets_one_eq_schreierOne]
  exact h 1 h1 (zero_add 1).symm

theorem schreierOrdinal_two (h2 : (2 : Ordinal.{0}) < ω₁) :
    schreierOrdinal 2 h2 = schreierTwo := by
  have h : ∀ (x : Ordinal.{0}) (hx : x < ω₁), x = 1 + 1 → schreierOrdinal x hx = schreierTwo := by
    rintro x hx rfl
    rw [schreierOrdinal_add_one, schreierOrdinal_one, schreierTwo_def]
  exact h 2 h2 one_add_one_eq_two.symm

/-- Every countable transfinite Schreier family $\mathcal{S}_\alpha$ ($\alpha < \omega_1$) belongs
to $\mathrm{FHC}(\mathbb{N})$ and is compact in $2^{\mathbb{N}}$ (`ZOO-fin.tex:461–463`). -/
theorem isFHC_and_isCantorCompact_schreierOrdinal (α : Ordinal.{0}) (hα : α < ω₁) :
    IsFHC (schreierOrdinal α hα) ∧ IsCantorCompact (schreierOrdinal α hα) := by
  revert hα
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro h0
    rw [schreierOrdinal_zero]
    refine ⟨inferInstance, ?_⟩
    rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
    intro A hAcl
    rw [mem_finiteSubsets_iff]
    by_contra hAinf
    have hinf : A.Infinite := hAinf
    obtain ⟨E, hEA, hEcard⟩ := hinf.exists_subset_card_eq 2
    have hmem : (E : Set ℕ) ∈ atMostSubsets ℕ 1 :=
      (mem_cantorClosure_iff_forall_finite_subset.mp hAcl) (E : Set ℕ) hEA E.finite_toSet
    have hle := (mem_atMostSubsets_iff.mp hmem).2
    rw [Set.ncard_coe_finset, hEcard] at hle
    omega
  | add_one β ih =>
    intro hβ1
    have hβ : β < ω₁ := (lt_add_one β).trans hβ1
    rw [schreierOrdinal_add_one]
    exact ⟨@instIsFHCSchreierStep _ (ih hβ).1,
      @IsCantorCompact.schreierStep _ (ih hβ).1 (ih hβ).2⟩
  | limit β hlim ih =>
    intro hβ
    rw [schreierOrdinal_limit β hlim hβ]
    have hfhc : ∀ k, IsFHC (schreierOrdinal (schreierFundSeq β hlim hβ k).1
        ((mem_Iio.mp (schreierFundSeq β hlim hβ k).2).trans hβ)) :=
      fun k ↦ (ih _ (mem_Iio.mp (schreierFundSeq β hlim hβ k).2) _).1
    exact ⟨@instIsFHCSchreierDiag _ hfhc,
      @isCantorCompact_schreierDiag _ hfhc fun k ↦
        (ih _ (mem_Iio.mp (schreierFundSeq β hlim hβ k).2) _).2⟩

instance instIsFHCSchreierOrdinal (α : Ordinal.{0}) (hα : α < ω₁) :
    IsFHC (schreierOrdinal α hα) :=
  (isFHC_and_isCantorCompact_schreierOrdinal α hα).1

theorem isCantorCompact_schreierOrdinal (α : Ordinal.{0}) (hα : α < ω₁) :
    IsCantorCompact (schreierOrdinal α hα) :=
  (isFHC_and_isCantorCompact_schreierOrdinal α hα).2

end SchreierHierarchy

/-! ### 3. Example 4.2: $c_0$- and $\ell_\infty$-products -/

section DisjointUnionProducts

/-- Disjoint-block union family $\mathcal{Q} = \bigcup_{n \in \mathbb{N}} \mathcal{Q}_n$ on an
ambient set $\Omega$ partitioned into $(V_n)_{n \in \mathbb{N}}$ (`ZOO-fin.tex:469`). -/
def disjointUnionFamily {Ω : Type*} (V : ℕ → Set Ω) (𝒬 : ∀ n, Set (Set (V n))) : Set (Set Ω) :=
  {F : Set Ω | F = ∅ ∨ ∃ n : ℕ, ∃ E ∈ 𝒬 n, F = Subtype.val '' E}

theorem disjointUnionFamily_def {Ω : Type*} (V : ℕ → Set Ω) (𝒬 : ∀ n, Set (Set (V n))) :
    disjointUnionFamily V 𝒬 =
      {F : Set Ω | F = ∅ ∨ ∃ n : ℕ, ∃ E ∈ 𝒬 n, F = Subtype.val '' E} := by rfl

theorem isFHC_disjointUnionFamily {Ω : Type*} {V : ℕ → Set Ω} (hcov_V : ⋃ n, V n = univ)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)] :
    IsFHC (disjointUnionFamily V 𝒬) where
  subset_mem D F hDF hF := by
    rw [disjointUnionFamily_def] at hF ⊢
    rcases hF with rfl | ⟨n, E, hE, rfl⟩
    · exact Or.inl (subset_empty_iff.mp hDF)
    · let E' : Set (V n) := Subtype.val ⁻¹' D
      have hE'sub : E' ⊆ E := fun z hz ↦ by
        rcases hDF hz with ⟨w, hwE, hwz⟩
        rwa [← Subtype.val_injective hwz]
      refine Or.inr ⟨n, E', IsHereditary.subset_mem hE'sub hE, Subset.antisymm ?_ ?_⟩
      · intro k hkD
        rcases hDF hkD with ⟨z, _, hzk⟩
        exact ⟨z, show z.1 ∈ D from hzk.symm ▸ hkD, hzk⟩
      · rintro _ ⟨z, hz, rfl⟩; exact hz
  covers k := by
    have hkU : k ∈ ⋃ n, V n := hcov_V.symm ▸ mem_univ k
    rcases mem_iUnion.mp hkU with ⟨n, hkn⟩
    let z : V n := ⟨k, hkn⟩
    refine ⟨{k}, Or.inr ⟨n, {z}, IsFHC.singleton_mem (𝒬 n) z, by ext x; simp [z]⟩,
      mem_singleton k⟩
  empty_mem := Or.inl rfl
  finite F hF := by
    rcases hF with rfl | ⟨n, E, hE, rfl⟩
    · exact finite_empty
    · exact (IsFHC.finite hE).image Subtype.val

/-- Extended combinatorial norm under $\mathcal{Q} = \bigcup_n \mathcal{Q}_n$ equals
$\sup_{n \in \mathbb{N}} \|x \upharpoonright V_n\|_{\mathcal{Q}_n}$. -/
theorem combENorm_disjointUnionFamily {Ω : Type*} (V : ℕ → Set Ω)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)] (x : Ω → ℝ) :
    combENorm (disjointUnionFamily V 𝒬) x =
      ⨆ n : ℕ, combENorm (𝒬 n) (fun z : V n ↦ x z.1) := by
  classical
  have hfin_Q : ∀ F ∈ disjointUnionFamily V 𝒬, F.Finite := by
    rintro F (rfl | ⟨n, E, hE, rfl⟩)
    · exact finite_empty
    · exact (IsFHC.finite hE).image Subtype.val
  rw [combENorm_eq_iSup_of_forall_finite hfin_Q]
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup_le fun n ↦ ?_)
  · rcases hF with hF0 | ⟨n, E, hE, hFE⟩
    · have hF_empty : F = ∅ := Finset.coe_eq_empty.mp hF0
      simp [hF_empty]
    · have hEfin : E.Finite := IsFHC.finite hE
      let S : Finset (V n) := hEfin.toFinset
      have hS_mem : (S : Set (V n)) ∈ 𝒬 n := by simpa [S] using hE
      have hsum : ∑ k ∈ F, |x k| = ∑ z ∈ S, |x z.1| := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k, by
          have hk' : k ∈ Subtype.val '' E := hFE ▸ Finset.mem_coe.mp hk
          rcases hk' with ⟨z, _, hzk⟩; exact hzk ▸ z.2⟩)
          (fun k hk ↦ by
            have hk_in : k ∈ Subtype.val '' E := hFE ▸ Finset.mem_coe.mp hk
            have hkVn : k ∈ V n := by rcases hk_in with ⟨z, _, hzk⟩; exact hzk ▸ z.2
            rcases hk_in with ⟨z, hzE, hzk⟩
            have hw : (⟨k, hkVn⟩ : V n) = z := Subtype.ext hzk.symm
            exact hEfin.mem_toFinset.mpr (hw.symm ▸ hzE))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun z hz ↦ ⟨z.1, Finset.mem_coe.mp (hFE.symm ▸ ⟨z, hEfin.mem_toFinset.mp hz, rfl⟩),
            Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum]
      refine le_iSup_of_le n ?_
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
      exact le_iSup₂_of_le S hS_mem le_rfl
  · rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ IsFHC.finite hG)]
    refine iSup₂_le fun S hS ↦ ?_
    let F : Finset Ω := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_mem : (F : Set Ω) ∈ disjointUnionFamily V 𝒬 :=
      Or.inr ⟨n, (S : Set (V n)), hS, by ext k; simp [F]⟩
    have hsum : ∑ z ∈ S, |x z.1| = ∑ k ∈ F, |x k| := by simp [F]
    rw [hsum]
    exact le_iSup₂_of_le F hF_mem le_rfl

/-- Compactness characterization of $\mathcal{Q} = \bigcup_n \mathcal{Q}_n$: when $(V_n)$ partitions
$\Omega$, $\mathcal{Q}$ is compact iff every $\mathcal{Q}_n$ is compact (`ZOO-fin.tex:469, 472`). -/
theorem isCantorCompact_disjointUnionFamily_iff {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)] :
    IsCantorCompact (disjointUnionFamily V 𝒬) ↔ ∀ n, IsCantorCompact (𝒬 n) := by
  let _ : IsFHC (disjointUnionFamily V 𝒬) := isFHC_disjointUnionFamily hcov 𝒬
  rw [isCantorCompact_iff_not_exists_strictMono]
  refine ⟨fun hno n ↦ ?_, fun hall ⟨C, hmono, hmem⟩ ↦ ?_⟩
  · rw [isCantorCompact_iff_not_exists_strictMono]
    rintro ⟨D, hDmono, hDmem⟩
    refine hno ⟨fun k ↦ Subtype.val '' D k, fun a b hab ↦ ?_, fun k ↦ Or.inr ⟨n, D k, hDmem k, rfl⟩⟩
    have hlt := hDmono hab
    refine ssubset_iff_subset_ne.mpr ⟨image_mono hlt.subset, fun heq ↦ hlt.ne ?_⟩
    exact Subtype.val_injective.image_injective heq
  · obtain ⟨x₀, hx₀1, _⟩ := exists_of_ssubset (hmono (show 0 < 1 by omega))
    rcases hmem 1 with h10 | ⟨n₀, E₁, _, hC1_eq⟩
    · exact notMem_empty x₀ (h10 ▸ hx₀1)
    · have hx₀_Vn₀ : x₀ ∈ V n₀ := by
        rcases hC1_eq ▸ hx₀1 with ⟨z, -, hzx⟩; exact hzx ▸ z.2
      have hsub_Vn₀ (k : ℕ) : C (k + 1) ⊆ V n₀ := by
        have hx₀_Ck : x₀ ∈ C (k + 1) :=
          hmono.monotone (Nat.succ_le_succ (Nat.zero_le k)) hx₀1
        rcases hmem (k + 1) with hk0 | ⟨n, E, _, hCk_eq⟩
        · exact False.elim (notMem_empty x₀ (hk0 ▸ hx₀_Ck))
        · have hx₀_Vn : x₀ ∈ V n := by
            rcases hCk_eq ▸ hx₀_Ck with ⟨z, -, hzx⟩; exact hzx ▸ z.2
          have hnn₀ : n = n₀ := by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) hx₀_Vn hx₀_Vn₀
          subst hnn₀
          rw [hCk_eq]; exact Subtype.coe_image_subset (V n) E
      let D (k : ℕ) : Set (V n₀) := Subtype.val ⁻¹' C (k + 1)
      have himg_D (k : ℕ) : Subtype.val '' D k = C (k + 1) := Subset.antisymm
        (fun _ ⟨z, hz, hzk⟩ ↦ hzk ▸ hz) (fun x hx ↦ ⟨⟨x, hsub_Vn₀ k hx⟩, hx, rfl⟩)
      have hD_mem (k : ℕ) : D k ∈ 𝒬 n₀ := by
        rcases hmem (k + 1) with hk0 | ⟨n, E, hE, hCk_eq⟩
        · have hD0 : D k = ∅ := by ext z; simp [D, hk0]
          rw [hD0]; exact IsFHC.empty_mem
        · have hx₀_Ck : x₀ ∈ C (k + 1) :=
            hmono.monotone (Nat.succ_le_succ (Nat.zero_le k)) hx₀1
          have hx₀_Vn : x₀ ∈ V n := by
            rcases hCk_eq ▸ hx₀_Ck with ⟨z, -, hzx⟩; exact hzx ▸ z.2
          have hnn₀ : n = n₀ := by
            by_contra hne
            exact disjoint_left.mp (hdisj hne) hx₀_Vn hx₀_Vn₀
          subst hnn₀
          have hDE : D k = E := Subtype.val_injective.image_injective ((himg_D k).trans hCk_eq)
          exact hDE ▸ hE
      have hD_mono : StrictMono D := fun a b hab ↦ by
        have hlt := hmono (Nat.add_lt_add_right hab 1)
        refine ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ hlt.subset hz, fun heq ↦ hlt.ne ?_⟩
        rw [← himg_D a, ← himg_D b, heq]
      exact (isCantorCompact_iff_not_exists_strictMono.mp (hall n₀)) ⟨D, hD_mono, hD_mem⟩

/-- In Example 4.2 (`ZOO-fin.tex:469`), when each block $V_n$ is finite, $\mathcal{Q} = \bigcup_n
\mathcal{Q}_n$ is compact. -/
theorem isCantorCompact_disjointUnionFamily_of_finite {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ) (hfin : ∀ n, (V n).Finite)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)] :
    IsCantorCompact (disjointUnionFamily V 𝒬) := by
  rw [isCantorCompact_disjointUnionFamily_iff hdisj hcov 𝒬]
  intro n
  have _ : Finite (V n) := (hfin n).to_subtype
  rw [isCantorCompact_iff_cantorClosure_subset_finiteSubsets]
  intro A _
  exact mem_finiteSubsets_iff.mpr (Set.toFinite A)

private def glueDisjointBlocks {Ω : Type*} {V : ℕ → Set Ω} (_hdisj : Pairwise (Disjoint on V))
    (hcov : ⋃ n, V n = univ) (f : ∀ n, V n → ℝ) : Ω → ℝ := fun k ↦
  let hk : ∃ n, k ∈ V n := mem_iUnion.mp (hcov.symm ▸ mem_univ k)
  f hk.choose ⟨k, hk.choose_spec⟩

private theorem glueDisjointBlocks_apply {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ)
    (f : ∀ n, V n → ℝ) (n : ℕ) (z : V n) :
    glueDisjointBlocks hdisj hcov f z.1 = f n z := by
  rcases z with ⟨k, hkn⟩
  dsimp only [glueDisjointBlocks]
  let hk : ∃ m, k ∈ V m := mem_iUnion.mp (hcov.symm ▸ mem_univ k)
  have hmn : hk.choose = n := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hk.choose_spec hkn
  revert hkn
  rw [← hmn]
  intro _
  rfl

/-- **Example 4.2 ($\ell_\infty$-product, `ZOO-fin.tex:469–470`)**: $\mathrm{FIN}(\bigcup_n
\mathcal{Q}_n)$ is linearly isometric to $(\prod_n \mathrm{FIN}(\mathcal{Q}_n))_{\ell_\infty}$. -/
def FinSpace.disjointUnionEquivLpTop {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)]
    [IsCover (disjointUnionFamily V 𝒬)] :
    FinSpace (disjointUnionFamily V 𝒬) ≃ₗᵢ[ℝ] lp (fun n : ℕ ↦ FinSpace (𝒬 n)) ⊤ := by
  have hslice_fin (x : FinSpace (disjointUnionFamily V 𝒬)) (n : ℕ) :
      IsFinMem (𝒬 n) (fun z : V n ↦ x z.1) := by
    rw [isFinMem_iff]
    refine lt_of_le_of_lt ?_ (isFinMem_iff.mp x.fin_mem')
    rw [combENorm_disjointUnionFamily]
    exact le_iSup (fun m ↦ combENorm (𝒬 m) (fun z : V m ↦ x z.1)) n
  have hslice_le (x : FinSpace (disjointUnionFamily V 𝒬)) (n : ℕ) :
      ‖(⟨fun z : V n ↦ x z.1, hslice_fin x n⟩ : FinSpace (𝒬 n))‖ ≤ ‖x‖ := by
    rw [FinSpace.norm_le_iff (norm_nonneg x), FinSpace.ofReal_norm _ x,
      combENorm_disjointUnionFamily]
    exact le_iSup (fun m ↦ combENorm (𝒬 m) (fun z : V m ↦ x z.1)) n
  refine
    { toFun := fun x ↦ ⟨fun n ↦ ⟨fun z : V n ↦ x z.1, hslice_fin x n⟩,
        memℓp_infty ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact hslice_le x n⟩⟩
      invFun := fun y ↦ ⟨glueDisjointBlocks hdisj hcov (fun n z ↦ y n z), by
        rw [isFinMem_iff, combENorm_disjointUnionFamily]
        refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal ‖y‖) fun n ↦ ?_)
          (ENNReal.ofReal_lt_top (r := ‖y‖))
        have hfn : (fun z : V n ↦ glueDisjointBlocks hdisj hcov (fun m w ↦ y m w) z.1) = y n := by
          ext z; exact glueDisjointBlocks_apply hdisj hcov _ n z
        rw [hfn, ← FinSpace.ofReal_norm (𝒬 n) (y n)]
        exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero y n)⟩
      left_inv := fun x ↦ by
        ext k
        obtain ⟨n, hkn⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ k)
        exact glueDisjointBlocks_apply hdisj hcov (fun m z ↦ x z.1) n ⟨k, hkn⟩
      right_inv := fun y ↦ by
        ext n z
        exact glueDisjointBlocks_apply hdisj hcov (fun m w ↦ y m w) n z
      map_add' := fun _ _ ↦ by ext n z; rfl
      map_smul' := fun _ _ ↦ by ext n z; rfl
      norm_map' := fun x ↦ by
        let y : lp (fun n : ℕ ↦ FinSpace (𝒬 n)) ⊤ :=
          ⟨fun n ↦ ⟨fun z : V n ↦ x z.1, hslice_fin x n⟩,
            memℓp_infty ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact hslice_le x n⟩⟩
        change ‖y‖ = ‖x‖
        refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) (hslice_le x)) ?_
        rw [FinSpace.norm_le_iff (norm_nonneg y), combENorm_disjointUnionFamily]
        refine iSup_le fun n ↦ ?_
        have hyn : (fun z : V n ↦ x z.1) = (y n : V n → ℝ) := rfl
        rw [hyn, ← FinSpace.ofReal_norm (𝒬 n) (y n)]
        exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero y n) }

/-- When each block $V_n$ is finite, $\mathrm{FIN}(\mathcal{Q}_n) = X_{\mathcal{Q}_n}$, giving
$\mathrm{FIN}(\bigcup_n \mathcal{Q}_n) \simeq_{\mathrm{isom}} (\prod_n X_{\mathcal{Q}_n})_\infty$
(`ZOO-fin.tex:470`). -/
def FinSpace.disjointUnionEquivLpTopCombSpace {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ) (hfin : ∀ n, (V n).Finite)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)]
    [IsCover (disjointUnionFamily V 𝒬)] :
    FinSpace (disjointUnionFamily V 𝒬) ≃ₗᵢ[ℝ] lp (fun n : ℕ ↦ CombSpace (𝒬 n)) ⊤ := by
  classical
  have hexh_all (n : ℕ) (g : V n → ℝ) : IsExhMem (𝒬 n) g := by
    have _ : Finite (V n) := (hfin n).to_subtype
    let _ : Fintype (V n) := Fintype.ofFinite (V n)
    exact isExhMem_of_finSupp (𝒬 n) Finset.univ g fun z hz ↦ absurd (Finset.mem_univ z) hz
  refine (FinSpace.disjointUnionEquivLpTop hdisj hcov 𝒬).trans
    { toFun := fun y ↦ ⟨fun n ↦ ⟨y n, hexh_all n (y n)⟩,
        memℓp_infty ⟨‖y‖, by
          rintro _ ⟨n, rfl⟩
          change (combENorm (𝒬 n) (y n)).toReal ≤ ‖y‖
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero y n⟩⟩
      invFun := fun z ↦ ⟨fun n ↦ ⟨z n, (z n).exh_mem'.isFinMem⟩,
        memℓp_infty ⟨‖z‖, by
          rintro _ ⟨n, rfl⟩
          change (combENorm (𝒬 n) (z n)).toReal ≤ ‖z‖
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero z n⟩⟩
      left_inv := fun y ↦ by ext n z; rfl
      right_inv := fun z ↦ by ext n w; rfl
      map_add' := fun _ _ ↦ by ext n w; rfl
      map_smul' := fun _ _ ↦ by ext n w; rfl
      norm_map' := fun y ↦ by
        refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg y) fun n ↦
            lp.norm_apply_le_norm ENNReal.top_ne_zero y n)
          (lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦
            lp.norm_apply_le_norm ENNReal.top_ne_zero _ n) }

/-- **Example 4.2 ($c_0$-product, `ZOO-fin.tex:469`)**: for a partition $(V_n)$ of $\Omega$ into
finite sets and $\mathcal{Q} = \bigcup_n \mathcal{Q}_n$, $X_{\mathcal{Q}}$ is linearly isometric to
the $c_0$-direct sum $(\bigoplus_n X_{\mathcal{Q}_n})_{c_0}$. -/
def CombSpace.disjointUnionEquivC0DirectSum {Ω : Type*} {V : ℕ → Set Ω}
    (hdisj : Pairwise (Disjoint on V)) (hcov : ⋃ n, V n = univ) (hfin : ∀ n, (V n).Finite)
    (𝒬 : ∀ n, Set (Set (V n))) [∀ n, IsFHC (𝒬 n)]
    [IsCover (disjointUnionFamily V 𝒬)] :
    CombSpace (disjointUnionFamily V 𝒬) ≃ₗᵢ[ℝ]
      C0DirectSum ℝ (fun n : ℕ ↦ CombSpace (𝒬 n)) := by
  classical
  have hexh_all (n : ℕ) (g : V n → ℝ) : IsExhMem (𝒬 n) g := by
    have _ : Finite (V n) := (hfin n).to_subtype
    let _ : Fintype (V n) := Fintype.ofFinite (V n)
    exact isExhMem_of_finSupp (𝒬 n) Finset.univ g fun z hz ↦ absurd (Finset.mem_univ z) hz
  have htend_slice (x : CombSpace (disjointUnionFamily V 𝒬)) :
      Tendsto (fun n : ℕ ↦ ‖(⟨fun z : V n ↦ x z.1, hexh_all n _⟩ : CombSpace (𝒬 n))‖)
        cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨E, hE⟩ := isExhMem_iff_forall_pos.mp x.exh_mem' (ε / 2) (half_pos hε)
    have hex_blk (k : Ω) : ∃ n : ℕ, k ∈ V n := mem_iUnion.mp (hcov.symm ▸ mem_univ k)
    choose blkOf hblkOf using hex_blk
    let N : ℕ := (E.image blkOf).sup (fun m : ℕ ↦ m) + 1
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hdisj_E : Disjoint (V n) (E : Set Ω) := disjoint_left.mpr fun k hkVn hkE ↦ by
      have hmn : blkOf k = n := by
        by_contra hne
        exact disjoint_left.mp (hdisj hne) (hblkOf k) hkVn
      have hle : n ≤ (E.image blkOf).sup (fun m : ℕ ↦ m) := by
        rw [← hmn]
        exact Finset.le_sup (f := fun m : ℕ ↦ m) (Finset.mem_image_of_mem blkOf hkE)
      omega
    have hle_eps2 : ‖(⟨fun z : V n ↦ x z.1, hexh_all n _⟩ : CombSpace (𝒬 n))‖ ≤ ε / 2 := by
      rw [CombSpace.norm_le_iff (half_pos hε).le]
      refine le_trans ?_ hE.le
      rw [combENorm_disjointUnionFamily]
      refine le_trans ?_ (le_iSup (fun m ↦
        combENorm (𝒬 m) (fun z : V m ↦ coordProj (E : Set Ω)ᶜ x z.1)) n)
      refine combENorm_mono_pointwise (𝒬 n) fun z ↦ ?_
      have hzE : z.1 ∉ (E : Set Ω) := disjoint_left.mp hdisj_E z.2
      rw [coordProj_apply_of_mem hzE]
    exact hle_eps2.trans_lt (half_lt_self hε)
  refine
    { toFun := fun x ↦ ⟨fun n ↦ ⟨fun z : V n ↦ x z.1, hexh_all n _⟩, htend_slice x⟩
      invFun := fun y ↦ ⟨glueDisjointBlocks hdisj hcov (fun n z ↦ y n z), by
        rw [isExhMem_iff_forall_pos]
        intro ε hε
        have ht : Tendsto (fun n : ℕ ↦ ‖y n‖) atTop (𝓝 0) := by
          rw [← Nat.cofinite_eq_atTop]; exact y.tendsto_norm_cofinite
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε)
        let E : Finset Ω := (Finset.range N).biUnion fun m ↦ (hfin m).toFinset
        refine ⟨E, ?_⟩
        rw [combENorm_disjointUnionFamily]
        refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal (ε / 2)) fun n ↦ ?_)
          (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
        by_cases hn : n < N
        · have h0 : (fun z : V n ↦ coordProj (E : Set Ω)ᶜ
              (glueDisjointBlocks hdisj hcov fun m w ↦ y m w) z.1) = 0 := by
            ext z
            have hzE : z.1 ∈ (E : Set Ω) := by
              rw [Finset.mem_coe, Finset.mem_biUnion]
              exact ⟨n, Finset.mem_range.mpr hn, (hfin n).mem_toFinset.mpr z.2⟩
            exact coordProj_apply_of_notMem (not_not_intro hzE)
          simp [h0]
        · have hle_n : ‖y n‖ ≤ ε / 2 := by
            have hlt := hN n (not_lt.mp hn)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
            exact hlt.le
          calc combENorm (𝒬 n) (fun z : V n ↦ coordProj (E : Set Ω)ᶜ
                (glueDisjointBlocks hdisj hcov fun m w ↦ y m w) z.1)
              ≤ combENorm (𝒬 n) (y n) := combENorm_mono_pointwise (𝒬 n) fun z ↦ by
                have hval := glueDisjointBlocks_apply hdisj hcov (fun m w ↦ y m w) n z
                exact (abs_coordProj_le (E : Set Ω)ᶜ _ z.1).trans_eq (by rw [hval])
            _ = ENNReal.ofReal ‖y n‖ := (CombSpace.ofReal_norm (𝒬 n) (y n)).symm
            _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hle_n⟩
      left_inv := fun x ↦ by
        ext k
        obtain ⟨n, hkn⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ k)
        exact glueDisjointBlocks_apply hdisj hcov (fun m z ↦ x z.1) n ⟨k, hkn⟩
      right_inv := fun y ↦ by
        ext n z
        exact glueDisjointBlocks_apply hdisj hcov (fun m w ↦ y m w) n z
      map_add' := fun _ _ ↦ by ext n z; rfl
      map_smul' := fun _ _ ↦ by ext n z; rfl
      norm_map' := fun x ↦ by
        let y : C0DirectSum ℝ (fun n : ℕ ↦ CombSpace (𝒬 n)) :=
          ⟨fun n ↦ ⟨fun z : V n ↦ x z.1, hexh_all n _⟩, htend_slice x⟩
        change ‖y‖ = ‖x‖
        refine le_antisymm ?_ ?_
        · rw [C0DirectSum.norm_le_iff (norm_nonneg x)]
          intro n
          rw [CombSpace.norm_le_iff (norm_nonneg x), CombSpace.ofReal_norm _ x,
            combENorm_disjointUnionFamily]
          exact le_iSup (fun m ↦ combENorm (𝒬 m) (fun z : V m ↦ x z.1)) n
        · rw [CombSpace.norm_le_iff (norm_nonneg y), combENorm_disjointUnionFamily]
          refine iSup_le fun n ↦ ?_
          have hyn : (fun z : V n ↦ x z.1) = (y n : V n → ℝ) := rfl
          rw [hyn, ← CombSpace.ofReal_norm (𝒬 n) (y n)]
          exact ENNReal.ofReal_le_ofReal (C0DirectSum.norm_apply_le_norm y n) }

end DisjointUnionProducts

end Papers.arxiv_2404_01733
