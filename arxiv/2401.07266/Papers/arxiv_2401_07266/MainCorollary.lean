module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.MainTheorem

/-!
# Corollary 1.3 (`\label{ex spex corollary}`), Matching Application, and Case (f) Witness

Corollary 1.3 (`main2.tex` lines 132–135), the matching spectral extremal application
(`main2.tex` line 140), and a concrete non-vacuity witness for Theorem 1.1 Case (f)
(`{C₄, 2 · P₃}` at `k = 1`, `d = 1`) for Byrne, Desai, and Tait, *A general theorem in spectral
extremal graph theory* (`arXiv:2401.07266`, `main2.tex`).

## Main declarations

- `Papers.«arxiv-2401.07266».isBigO_exFamily_of_isBigO_exConnected`,
  `Papers.«arxiv-2401.07266».not_familyFree_completeBipartite_succ_of_ex_or_exConnected_lt_one`,
  `Papers.«arxiv-2401.07266».spexFamily_subset_exFamily_corollary`,
  `Papers.«arxiv-2401.07266».spexFamily_subset_exConnected_corollary`
- `Papers.«arxiv-2401.07266».spexFamily_matchingGraph_eventually`,
  `Papers.«arxiv-2401.07266».case_f_c4_witness`

## Source correspondence

Corresponds to `main2.tex`, Corollary 1.3
(`\label{ex spex corollary}`, lines 132–135) and Matchings application (line 140).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Corollary 1.3 (`\label{ex spex corollary}`) -/

/-- If `ex_c(n, ℱ) = O(n)`, then `ex(n, ℱ) = O(n)`. -/
theorem isBigO_exFamily_of_isBigO_exConnected {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : (fun n : ℕ ↦ (exConnected n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨C', _, hC'_ub⟩ := exists_real_forall_exFamily_le_mul_of_exists_exConnected_le
    ⟨C, N, fun m hm ↦ by
      have h1 := hN m hm
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1⟩
  exact (isBigO_exFamily_iff ℱ).mpr ⟨max 1 C', lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun n ↦ (hC'_ub n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))⟩

private lemma connected_completeBipartiteGraph_fin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Connected := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ w : Fin a ⊕ Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).Reachable w (.inr ⟨0, hb⟩) :=
    fun | .inl _ => Adj.reachable (by simp)
        | .inr _ => (Adj.reachable (by simp) : (completeBipartiteGraph (Fin a) (Fin b)).Reachable
            (.inr _) (.inl ⟨0, ha⟩)).trans (Adj.reachable (by simp))
  exact (hto u).trans (hto v).symm

private lemma card_edgeFinset_completeBipartiteGraph_fin (a b : ℕ) :
    (by classical exact (completeBipartiteGraph (Fin a) (Fin b)).edgeFinset.card) = a * b := by
  classical
  rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, coe_edgeFinset,
    encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Fintype.card_fin]
  norm_cast

private lemma not_familyFree_completeBipartite_succ_of_bound
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (H : ∀ n : ℕ, SimpleGraph (Fin k ⊕ Fin (n - k))) [∀ n, DecidableRel (H n).Adj]
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (H n)) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (H n)))
    {Q C₀ : ℝ} (hQ : Q < 1)
    (hH_edges : ∀ᶠ n : ℕ in Filter.atTop,
      ((H n).edgeFinset.card : ℝ) ≤
        (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀) :
    ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) := by
  classical
  intro hfree
  let N₀ : ℕ := max (k + 2) (Nat.ceil (((k.choose 2 : ℝ) + 2 * (k : ℝ) + 1 + C₀ + 1) / (1 - Q)))
  have hsub_all : ∀ n : ℕ, completeBipartiteGraph (Fin (k + 1)) (Fin (n - (k + 1))) ⊑
      completeBipartiteGraph (Fin (k + 1)) ℕ := fun n ↦
    ⟨⟨⟨Sum.map id Fin.val, fun {x y} hxy ↦ by rcases x with a | b <;> rcases y with a' | b' <;>
      simp_all⟩, Function.injective_id.sumMap Fin.val_injective⟩⟩
  have hbad_edge : ∀ n : ℕ, N₀ ≤ n → ((H n).edgeFinset.card : ℝ) ≤
      (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + Q * (n : ℝ) + C₀ →
      (k + 1) * (n - (k + 1)) ≤ (H n).edgeFinset.card → False := fun n hn hHb hle ↦ by
    have hkn : k ≤ n := by omega
    have hk1n : k + 1 ≤ n := by omega
    have hle_r : ((k + 1 : ℕ) : ℝ) * ((n - (k + 1) : ℕ) : ℝ) ≤ ((H n).edgeFinset.card : ℝ) := by
      exact_mod_cast hle
    rw [Nat.cast_sub hk1n] at hle_r; rw [Nat.cast_sub hkn] at hHb
    have hmul := (div_le_iff₀ (sub_pos.mpr hQ)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    push_cast at hle_r; linarith
  have hcard_H : ∀ n, k ≤ n → Fintype.card (Fin k ⊕ Fin (n - k)) = n := fun n hn ↦ by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hcard_K : ∀ n, k + 1 ≤ n → Fintype.card (Fin (k + 1) ⊕ Fin (n - (k + 1))) = n :=
    fun n hn ↦ by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rcases hEX with hex | hexc
  · obtain ⟨n, ⟨⟨hEX_n, hHb⟩, hn⟩⟩ :=
      ((hex.and hH_edges).and (Filter.eventually_ge_atTop N₀)).exists
    have hle := card_edgeFinset_le_exFamily_of_fintype (hfree.of_isContained (hsub_all n))
    have hex_n := (isGraphInEX_iff.mp hEX_n).2
    rw [hcard_H n (by omega)] at hex_n
    rw [hcard_K n (by omega), ← hex_n, card_edgeFinset_completeBipartiteGraph_fin] at hle
    exact hbad_edge n hn hHb hle
  · obtain ⟨n, ⟨⟨hEX_n, hHb⟩, hn⟩⟩ :=
      ((hexc.and hH_edges).and (Filter.eventually_ge_atTop N₀)).exists
    have hconn := connected_completeBipartiteGraph_fin
      (by omega : 1 ≤ k + 1) (by omega : 1 ≤ n - (k + 1))
    have hle := card_edgeFinset_le_exConnected_of_fintype hconn (hfree.of_isContained (hsub_all n))
    have hex_n := (isGraphInEXConnected_iff.mp hEX_n).2.2
    rw [hcard_H n (by omega)] at hex_n
    rw [hcard_K n (by omega), ← hex_n, card_edgeFinset_completeBipartiteGraph_fin] at hle
    exact hbad_edge n hn hHb hle

/-- If `K_k + X n ∈ EX(n, ℱ)` or `EX_c(n, ℱ)` eventually with `e(X n) ≤ Q n + C₀` for `Q < 1`,
then `K_{k + 1, ∞}` is not `ℱ`-free. -/
theorem not_familyFree_completeBipartite_succ_of_ex_or_exConnected_lt_one
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))))
    {Q : ℝ} (hQ : Q < 1)
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hX_edges
  refine not_familyFree_completeBipartite_succ_of_bound (C₀ := C₀)
    (fun n ↦ (⊤ : SimpleGraph (Fin k)).join (X n)) hEX hQ (hC₀.mono fun n hn ↦ ?_)
  have hn' : ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀ := by convert hn
  rw [card_edgeFinset_join_top_eq]
  have : ((k.choose 2 + k * (n - k) + (X n).edgeFinset.card : ℕ) : ℝ) =
      (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + ((X n).edgeFinset.card : ℝ) := by
    push_cast; ring
  linarith

private lemma not_familyFree_completeBipartite_succ_of_join_lt_one
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))) [∀ n, DecidableRel (X n).Adj]
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))))
    {Q : ℝ} (hQ : Q < 1)
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) :
    ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) := by
  obtain ⟨C₀, hC₀⟩ := hX_edges
  refine not_familyFree_completeBipartite_succ_of_bound (C₀ := C₀)
    (fun n ↦ (⊤ : SimpleGraph (Fin k)).join (X n)) hEX hQ (hC₀.mono fun n hn ↦ ?_)
  rw [card_edgeFinset_join_top_eq]
  have : ((k.choose 2 + k * (n - k) + (X n).edgeFinset.card : ℕ) : ℝ) =
      (k.choose 2 : ℝ) + (k : ℝ) * ((n - k : ℕ) : ℝ) + ((X n).edgeFinset.card : ℝ) := by
    push_cast; ring
  linarith

private lemma connected_of_completeBipartiteGraph_isContained {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hsub : completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ G) : G.Connected := by
  obtain ⟨f⟩ := hsub
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).2
  have hconn := connected_completeBipartiteGraph_fin hk (by omega : 1 ≤ n - k)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj u; obtain ⟨b, rfl⟩ := hsurj v; exact (hconn a b).map f.toHom

private lemma nonneg_of_eventually_card_le_linear {k : ℕ}
    (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))) [∀ n, DecidableRel (X n).Adj] {Q C₀ : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) : 0 ≤ Q := by
  by_contra! hQ
  obtain ⟨n, hn1, hn2⟩ :=
    (h.and (Filter.eventually_ge_atTop (Nat.ceil ((C₀ + 1) / (-Q))))).exists
  have hm := (div_le_iff₀ (neg_pos.mpr hQ)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn2))
  have hnn : (0 : ℝ) ≤ ((X n).edgeFinset.card : ℝ) := Nat.cast_nonneg _
  rw [mul_comm, neg_mul] at hm; linarith

private lemma isBigO_of_eventually_le_linear (f : ℕ → ℕ)
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ C * (n : ℝ)) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound (max 0 C) (hC.mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Nat.cast_nonneg _))

private lemma isBigO_exFamily_of_ex_or_exConnected_bound
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    {H : ∀ n : ℕ, SimpleGraph (Fin k ⊕ Fin (n - k))}
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (H n)) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (H n)))
    {C : ℝ} (hC : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((H n).edgeFinset.card : ℝ)) ≤ C * (n : ℝ)) :
    (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have hcard : ∀ n, k ≤ n → Fintype.card (Fin k ⊕ Fin (n - k)) = n := fun n hn ↦ by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rcases hEX with hex | hexc
  · exact isBigO_of_eventually_le_linear (exFamily · ℱ)
      ⟨C, ((hex.and hC).and (Filter.eventually_ge_atTop k)).mono fun n ⟨⟨hn, hcn⟩, hkn⟩ ↦ by
        have heq := (isGraphInEX_iff.mp hn).2; rw [hcard n hkn] at heq; rw [← heq]; exact hcn⟩
  · exact isBigO_exFamily_of_isBigO_exConnected (isBigO_of_eventually_le_linear (exConnected · ℱ)
      ⟨C, ((hexc.and hC).and (Filter.eventually_ge_atTop k)).mono fun n ⟨⟨hn, hcn⟩, hkn⟩ ↦ by
        have heq := (isGraphInEXConnected_iff.mp hn).2.2
        rw [hcard n hkn] at heq; rw [← heq]; exact hcn⟩)

private lemma isBigO_exFamily_of_join_bound
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    {X : ∀ n : ℕ, SimpleGraph (Fin (n - k))} [∀ n, DecidableRel (X n).Adj]
    (hEX : (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))))
    {C : ℝ} (hC : ∀ᶠ n : ℕ in Filter.atTop,
      (((⊤ : SimpleGraph (Fin k)).join (X n)).edgeFinset.card : ℝ) ≤ C * (n : ℝ)) :
    (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isBigO_exFamily_of_ex_or_exConnected_bound hEX (C := C) (hC.mono fun n hn ↦ ?_)
  convert hn

private lemma eventually_card_join_top_le_of_edges {k : ℕ}
    {X : ∀ n : ℕ, SimpleGraph (Fin (n - k))} [∀ n, DecidableRel (X n).Adj] {Q C₀ : ℝ}
    (hX : ∀ᶠ n : ℕ in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((⊤ : SimpleGraph (Fin k)).join (X n)).edgeFinset.card : ℝ) ≤
        ((k.choose 2 + k : ℝ) + max 0 Q + max 0 C₀) * (n : ℝ) := by
  refine (hX.and (Filter.eventually_ge_atTop (max 1 k))).mono fun n ⟨hcn, hkn⟩ ↦ ?_
  rw [card_edgeFinset_join_top_eq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 k).trans hkn
  have hC_n : C₀ ≤ max 0 C₀ * (n : ℝ) :=
    (le_max_right 0 C₀).trans (le_mul_of_one_le_right (le_max_left 0 C₀) hn1)
  have hQn : Q * (n : ℝ) ≤ max 0 Q * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right 0 Q) (by linarith)
  push_cast
  nlinarith [show ((n - k : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n k,
    Nat.cast_nonneg (α := ℝ) (k.choose 2)]

private lemma isGraphInEXContains_of_ex_or_exConnected {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {H : ∀ n : ℕ, SimpleGraph (Fin k ⊕ Fin (n - k))}
    (hsub : ∀ n, k ≤ n → completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ H n)
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (H n)) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (H n))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ (H n) := by
  classical
  have mkIso : ∀ n, k ≤ n → Σ e : Fin n ≃ Fin k ⊕ Fin (n - k), (H n).comap e ≃g H n :=
    fun n hn ↦ by
      have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
      exact ⟨e, Iso.comap e _⟩
  rcases hEX with hex | hexc
  · refine (hex.and (Filter.eventually_ge_atTop k)).mono fun n ⟨hn, hkn⟩ ↦ ?_
    obtain ⟨_, isoH⟩ := mkIso n hkn
    have hmem : (H n).comap _ ∈ EXFamily n ℱ :=
      isGraphInEX_fin_iff.mp ((isGraphInEX_iso_iff isoH).mpr hn)
    exact (isGraphInEXContains_iso_iff isoH).mp (isGraphInEXContains_fin_iff.mpr
      (mem_EXContains_of_mem_EXFamily hmem ((hsub n hkn).trans ⟨isoH.symm.toCopy⟩)))
  · refine (hexc.and (Filter.eventually_ge_atTop (k + 1))).mono fun n ⟨hn, hkn1⟩ ↦ ?_
    obtain ⟨_, isoH⟩ := mkIso n (by omega)
    have hmem : (H n).comap _ ∈ EXConnected n ℱ :=
      isGraphInEXConnected_fin_iff.mp ((isGraphInEXConnected_iso_iff isoH).mpr hn)
    have hle : exContains n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ ≤
        exConnected n ℱ := by
      rw [exContains_def, Finset.sup_le_iff]
      intro G hG; obtain ⟨hG_sub, hG_free⟩ := (Finset.mem_filter.mp hG).2
      exact card_edgeFinset_le_exConnected
        (connected_of_completeBipartiteGraph_isContained hk hkn1 hG_sub) hG_free
    exact (isGraphInEXContains_iso_iff isoH).mp (isGraphInEXContains_fin_iff.mpr
      (mem_EXContains_of_mem_EXConnected_of_le hmem
        ((hsub n (by omega)).trans ⟨isoH.symm.toCopy⟩) hle))

private lemma spex_subset_ex_or_exConnected_of_iso {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ}
    {H : ∀ n : ℕ, SimpleGraph (Fin k ⊕ Fin (n - k))}
    (hsp : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g H n)) :
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (H n)) →
      ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXFamily n ℱ) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (H n)) →
      ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXConnected n ℱ) := by
  have mkIso : ∀ n, k ≤ n → Σ e : Fin n ≃ Fin k ⊕ Fin (n - k), (H n).comap e ≃g H n :=
    fun n hn ↦ by
      have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
      exact ⟨e, Iso.comap e _⟩
  refine ⟨fun hEX ↦ ?_, fun hEX ↦ ?_⟩
  · filter_upwards [hsp, hEX, Filter.eventually_ge_atTop k] with n hn_sp hn_ex hkn G hG
    obtain ⟨_, isoH⟩ := mkIso n hkn; obtain ⟨e⟩ := (hn_sp G).mp hG
    exact mem_EXFamily_of_iso (isGraphInEX_fin_iff.mp ((isGraphInEX_iso_iff isoH).mpr hn_ex))
      (isoH.trans e.symm)
  · filter_upwards [hsp, hEX, Filter.eventually_ge_atTop k] with n hn_sp hn_ex hkn G hG
    obtain ⟨_, isoH⟩ := mkIso n hkn; obtain ⟨e⟩ := (hn_sp G).mp hG
    exact mem_EXConnected_of_iso
      (isGraphInEXConnected_fin_iff.mp ((isGraphInEXConnected_iso_iff isoH).mpr hn_ex))
      (isoH.trans e.symm)

private lemma spex_subset_ex_or_exConnected_of_join_bot {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k) {X : ∀ n : ℕ, SimpleGraph (Fin (n - k))}
    (hsp : ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆
      EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ) :
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) →
      ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXFamily n ℱ) ∧
    ((∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) →
      ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXConnected n ℱ) := by
  have hle_bot : ∀ (n : ℕ) (eqvV : Fin n ≃ Fin k ⊕ Fin (n - k)),
      (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))) ⊑
        ((⊤ : SimpleGraph (Fin k)).join (X n)).comap eqvV := fun n eqvV ↦
    ⟨(Iso.comap eqvV _).symm.toCopy.comp
      (Copy.ofLE _ _ (by rintro (i | a) (i' | a') h <;> simp_all))⟩
  refine ⟨fun hEX ↦ ?_, fun hEX ↦ ?_⟩
  · filter_upwards [hsp, hEX, Filter.eventually_ge_atTop k] with n hn_sp hn_ex hkn G hG
    have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
    have hmem := isGraphInEX_fin_iff.mp ((isGraphInEX_iso_iff (Iso.comap eqvV _)).mpr hn_ex)
    exact EXContains_subset_EXFamily hmem (hle_bot n eqvV) (hn_sp hG)
  · filter_upwards [hsp, hEX, Filter.eventually_ge_atTop (k + 1)] with n hn_sp hn_ex hkn G hG
    have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
    have hmem :=
      isGraphInEXConnected_fin_iff.mp ((isGraphInEXConnected_iso_iff (Iso.comap eqvV _)).mpr hn_ex)
    have hG_ex := hn_sp hG
    have hG_bip : completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ G :=
      IsContained.trans ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k _)⟩
        (by classical exact (mem_EXContains_iff.mp hG_ex).1)
    exact mem_EXConnected_of_mem_EXContains_of_le hG_ex
      (connected_of_completeBipartiteGraph_isContained hk hkn hG_bip)
      (exConnected_le_exContains_of_mem_EXConnected hmem (hle_bot n eqvV))

private lemma spex_cor_case_a {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (ha : (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEX ℱ (completeBipartiteGraph (Fin k) (Fin (n - k)))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ (completeBipartiteGraph (Fin k) (Fin (n - k))))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k))) := by
  classical
  have hnot := not_familyFree_completeBipartite_succ_of_bound
    (fun n ↦ completeBipartiteGraph (Fin k) (Fin (n - k))) ha (Q := 0) (C₀ := 0)
    zero_lt_one (Filter.Eventually.of_forall fun n ↦ by
      have hcard : (completeBipartiteGraph (Fin k) (Fin (n - k))).edgeFinset.card =
          k * (n - k) := by
        convert card_edgeFinset_completeBipartiteGraph_fin k (n - k)
      rw [hcard]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)])
  have hex_O := isBigO_exFamily_of_ex_or_exConnected_bound ha (C := (k : ℝ))
    (Filter.Eventually.of_forall fun n ↦ by
      rw [card_edgeFinset_completeBipartiteGraph_fin]
      exact_mod_cast (Nat.mul_le_mul_left k (Nat.sub_le n k)))
  exact spexFamily_case_a hk hex_O hnot
    (isGraphInEXContains_of_ex_or_exConnected hk (fun _ _ ↦ ⟨Copy.id _⟩) ha)

private lemma spex_cor_case_b {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hb : (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
  have hnot := not_familyFree_completeBipartite_succ_of_join_lt_one (fun _ ↦ ⊥)
    hb (Q := 0) zero_lt_one ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  have hex_O := isBigO_exFamily_of_join_bound hb
    (eventually_card_join_top_le_of_edges (Q := 0) (C₀ := 0)
      (Filter.Eventually.of_forall fun _ ↦ by simp))
  exact spexFamily_case_b hk hex_O hnot
    (isGraphInEXContains_of_ex_or_exConnected hk
      (H := fun n ↦ (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))
      (fun _ _ ↦ ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k _)⟩) hb)

private lemma spex_cor_case_c {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hc : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (joinTopEdgeBot k (n - k))) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (joinTopEdgeBot k (n - k)))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k)) := by
  have hnot := not_familyFree_completeBipartite_succ_of_join_lt_one
    (fun n ↦ edgePlusBot (n - k)) hc (Q := 0) zero_lt_one
    ⟨1, Filter.Eventually.of_forall fun n ↦ by
      rw [card_edgeFinset_edgePlusBot]; split_ifs <;> norm_num⟩
  have hex_O := isBigO_exFamily_of_join_bound hc
    (eventually_card_join_top_le_of_edges (Q := 0) (C₀ := 1)
      (Filter.Eventually.of_forall fun n ↦ by
        rw [card_edgeFinset_edgePlusBot]; split_ifs <;> norm_num))
  exact spexFamily_case_c hk hex_O hnot
    (isGraphInEXContains_of_ex_or_exConnected hk
      (H := fun n ↦ joinTopEdgeBot k (n - k))
      (fun n _ ↦ ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k (edgePlusBot (n - k)))⟩) hc)

private lemma spex_cor_case_d {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hfin : ℱ.Finite) {Q : ℝ} (hQ : Q < 3 / 4) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))))
    {C₀ : ℝ} (hC₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) :
    ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆
      EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ := by
  classical
  have hC₀' : ∀ᶠ n : ℕ in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀ :=
    hC₀.mono fun n hn ↦ by convert hn
  exact spexFamily_case_d hk
    (isBigO_exFamily_of_join_bound hEX (eventually_card_join_top_le_of_edges hC₀'))
    (not_familyFree_completeBipartite_succ_of_join_lt_one X hEX
      (by linarith : Q < 1) ⟨C₀, hC₀'⟩)
    hfin (nonneg_of_eventually_card_le_linear X hC₀') hQ X
    (isGraphInEXContains_of_ex_or_exConnected hk
      (H := fun n ↦ (⊤ : SimpleGraph (Fin k)).join (X n))
      (fun n _ ↦ ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k (X n))⟩) hEX) ⟨C₀, hC₀⟩

private lemma spex_cor_case_f {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hfin : ℱ.Finite) {Q : ℝ} (hQ : Q < 1) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))))
    {C₀ : ℝ} (hC₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀)
    (d B_d : ℕ) (hd : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact {u : Fin (n - k) | (X n).degree u ≠ d}.ncard) ≤ B_d)
    (hs : ¬ FamilyFree ℱ (infiniteJoinStars k d)) :
    ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆
      EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ := by
  classical
  have hC₀' : ∀ᶠ n : ℕ in Filter.atTop, ((X n).edgeFinset.card : ℝ) ≤ Q * (n : ℝ) + C₀ :=
    hC₀.mono fun n hn ↦ by convert hn
  exact spexFamily_case_f hk
    (isBigO_exFamily_of_join_bound hEX (eventually_card_join_top_le_of_edges hC₀'))
    (not_familyFree_completeBipartite_succ_of_join_lt_one X hEX hQ ⟨C₀, hC₀'⟩)
    hfin X
    (isGraphInEXContains_of_ex_or_exConnected hk
      (H := fun n ↦ (⊤ : SimpleGraph (Fin k)).join (X n))
      (fun n _ ↦ ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k (X n))⟩) hEX)
    (le_max_left (3 / 4) Q) ⟨C₀, hC₀.mono fun n hn ↦ hn.trans (by gcongr; exact le_max_right _ _)⟩
    d ⟨B_d, hd⟩ hs

/-- **Corollary 1.3 (EX version, `\label{ex spex corollary}`, `main2.tex` lines 132–135)**:
replacing `EX^{K_{k, n-k}}(n, ℱ)` and `ex(n, ℱ) = O(n)` in Theorem 1.1 (a)–(d) or (f) (`Q < 1`)
with `EX(n, ℱ) ∋ H` yields `SPEXFamily n ℱ ⊆ EXFamily n ℱ` for all sufficiently large `n`. -/
theorem spexFamily_subset_exFamily_corollary {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k)
    (h : (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEX ℱ (completeBipartiteGraph (Fin k) (Fin (n - k)))) ∨
      (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEX ℱ (joinTopEdgeBot k (n - k))) ∨
      (ℱ.Finite ∧ ∃ Q : ℝ, Q < 3 / 4 ∧ ∃ X : ∀ n : ℕ, SimpleGraph (Fin (n - k)),
        (∀ᶠ n : ℕ in Filter.atTop,
          IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∧
        (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
          (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀)) ∨
      (ℱ.Finite ∧ ∃ Q : ℝ, Q < 1 ∧ ∃ X : ∀ n : ℕ, SimpleGraph (Fin (n - k)),
        (∀ᶠ n : ℕ in Filter.atTop,
          IsGraphInEX ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∧
        (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
          (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) ∧
        ∃ d B_d : ℕ,
          (∀ᶠ n : ℕ in Filter.atTop,
            (by classical exact {u : Fin (n - k) | (X n).degree u ≠ d}.ncard) ≤ B_d) ∧
          ¬ FamilyFree ℱ (infiniteJoinStars k d))) :
    ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXFamily n ℱ := by
  rcases h with ha | hb | hc | ⟨hfin, Q, hQ, X, hEX, C₀, hC₀⟩ |
      ⟨hfin, Q, hQ, X, hEX, ⟨C₀, hC₀⟩, d, B_d, hd, hs⟩
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_a hk (Or.inl ha))).1 ha
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_b hk (Or.inl hb))).1 hb
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_c hk (Or.inl hc))).1 hc
  · exact (spex_subset_ex_or_exConnected_of_join_bot hk
      (spex_cor_case_d hk hfin hQ X (Or.inl hEX) hC₀)).1 hEX
  · exact (spex_subset_ex_or_exConnected_of_join_bot hk
      (spex_cor_case_f hk hfin hQ X (Or.inl hEX) hC₀ d B_d hd hs)).1 hEX

/-- **Corollary 1.3 (EX_c version, `\label{ex spex corollary}`, `main2.tex` lines 132–135)**:
replacing `EX^{K_{k, n-k}}(n, ℱ)` and `ex(n, ℱ) = O(n)` in Theorem 1.1 (a)–(d) or (f) (`Q < 1`)
with `EXConnected(n, ℱ) ∋ H` yields `SPEXFamily n ℱ ⊆ EXConnected n ℱ` for all large `n`. -/
theorem spexFamily_subset_exConnected_corollary {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {k : ℕ} (hk : 1 ≤ k)
    (h : (∀ᶠ n : ℕ in Filter.atTop,
        IsGraphInEXConnected ℱ (completeBipartiteGraph (Fin k) (Fin (n - k)))) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ
        ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∨
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXConnected ℱ (joinTopEdgeBot k (n - k))) ∨
      (ℱ.Finite ∧ ∃ Q : ℝ, Q < 3 / 4 ∧ ∃ X : ∀ n : ℕ, SimpleGraph (Fin (n - k)),
        (∀ᶠ n : ℕ in Filter.atTop,
          IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∧
        (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
          (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀)) ∨
      (ℱ.Finite ∧ ∃ Q : ℝ, Q < 1 ∧ ∃ X : ∀ n : ℕ, SimpleGraph (Fin (n - k)),
        (∀ᶠ n : ℕ in Filter.atTop,
          IsGraphInEXConnected ℱ ((⊤ : SimpleGraph (Fin k)).join (X n))) ∧
        (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
          (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) ∧
        ∃ d B_d : ℕ,
          (∀ᶠ n : ℕ in Filter.atTop,
            (by classical exact {u : Fin (n - k) | (X n).degree u ≠ d}.ncard) ≤ B_d) ∧
          ¬ FamilyFree ℱ (infiniteJoinStars k d))) :
    ∀ᶠ n : ℕ in Filter.atTop, SPEXFamily n ℱ ⊆ EXConnected n ℱ := by
  rcases h with ha | hb | hc | ⟨hfin, Q, hQ, X, hEX, C₀, hC₀⟩ |
      ⟨hfin, Q, hQ, X, hEX, ⟨C₀, hC₀⟩, d, B_d, hd, hs⟩
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_a hk (Or.inr ha))).2 ha
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_b hk (Or.inr hb))).2 hb
  · exact (spex_subset_ex_or_exConnected_of_iso (spex_cor_case_c hk (Or.inr hc))).2 hc
  · exact (spex_subset_ex_or_exConnected_of_join_bot hk
      (spex_cor_case_d hk hfin hQ X (Or.inr hEX) hC₀)).2 hEX
  · exact (spex_subset_ex_or_exConnected_of_join_bot hk
      (spex_cor_case_f hk hfin hQ X (Or.inr hEX) hC₀ d B_d hd hs)).2 hEX

/-! ### 2. Matching Application (`main2.tex` line 140) -/

/-- **Matching application (`main2.tex` line 140)**: for every `k ≥ 1` and sufficiently large `n`,
`G ∈ SPEXFamily n {toFinGraphSigma ((k + 1) K₂)}` iff `G ≃g K_k + \overline{K_{n - k}}`. -/
theorem spexFamily_matchingGraph_eventually {k : ℕ} (hk : 1 ≤ k) :
    let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
      {toFinGraphSigma (sigmaGraph fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2)))}
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
      G ∈ SPEXFamily n ℱ ↔
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
  intro ℱ
  let M := sigmaGraph fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2))
  have hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    isBigO_of_eventually_le_linear (exFamily · ℱ)
      ⟨(k : ℝ) + (k.choose 2 : ℝ), Filter.eventually_atTop.mpr ⟨3 * k + 2, fun n hn ↦ by
        rw [show exFamily n ℱ = extremalNumber n M from exFamily_singleton_toFinGraphSigma M,
          extremalNumber_matchingGraph_large (by omega)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h1 : ((k * (n - k) + k.choose 2 : ℕ) : ℝ) ≤
            (k : ℝ) * (n : ℝ) + (k.choose 2 : ℝ) * (n : ℝ) := by
          push_cast
          nlinarith [show ((n - k : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n k,
            Nat.cast_nonneg (α := ℝ) (k.choose 2), Nat.cast_nonneg (α := ℝ) k]
        exact h1.trans_eq (by ring)⟩⟩
  have hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ) := fun hfree ↦
    (familyFree_singleton_toFinGraphSigma M _).mp hfree
      ⟨⟨⟨fun x ↦ if x.2 = 0 then .inl x.1 else .inr x.1.val, fun {p q} hpq ↦ by
          rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
          obtain ⟨rfl, hne⟩ := (sigmaGraph_adj_mk
            (fun _ : Fin (k + 1) ↦ (⊤ : SimpleGraph (Fin 2))) j₁ j₂).mp hpq
          fin_cases j₁ <;> fin_cases j₂ <;> simp_all⟩,
        fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
          fin_cases j₁ <;> fin_cases j₂
          · have h1 : i₁ = i₂ := Sum.inl.inj heq
            rcases h1 with rfl; rfl
          · exact absurd heq (by simp)
          · exact absurd heq (by simp)
          · have h1 : i₁.val = i₂.val := Sum.inr.inj heq
            obtain rfl : i₁ = i₂ := Fin.ext h1; rfl⟩⟩
  have hb : ∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
      (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
      ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) := by
    classical
    refine Filter.eventually_atTop.mpr ⟨3 * k + 2, fun n hn ↦ ?_⟩
    let H := (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))
    have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hfree : FamilyFree ℱ H := (familyFree_singleton_toFinGraphSigma M H).mpr
      ((free_matchingGraph_iff_not_hasMatchingOfSize k).mpr
        (not_hasMatchingOfSize_join_top_bot k (n - k)))
    have hsub : completeBipartiteGraph (Fin k) (Fin (n - k)) ⊑ H :=
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k _)⟩
    have hle1 := card_edgeFinset_le_exContains_of_fintype hsub hfree
    have hle2 :=
      (exContains_le_exFamily n (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ).trans_eq
        ((exFamily_singleton_toFinGraphSigma M).trans
          (extremalNumber_matchingGraph_large (by omega)))
    rw [hcard, card_edgeFinset_join_top_bot] at hle1
    refine isGraphInEXContains_iff.mpr ⟨hsub, hfree, ?_⟩
    rw [hcard, card_edgeFinset_join_top_bot]; omega
  exact spexFamily_case_b hk hex hnot_bip hb

/-! ### 3. Case (f) Non-Vacuity Witness (`{C₄, 2 · P₃}` at `k = 1, d = 1`) -/

private lemma walk_sigma_fst_eq {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)} :
    ∀ {u v : Σ i, W i}, (sigmaGraph G).Walk u v → u.1 = v.1
  | _, _, .nil => rfl
  | _, _, .cons h q => h.1.trans (walk_sigma_fst_eq q)

private lemma isAcyclic_twoP3 :
    (sigmaGraph fun _ : Fin 2 ↦ pathGraph 3).IsAcyclic := fun v c hc ↦ by
  have hfst : ∀ w ∈ c.support.tail, w.1 = v.1 := fun w hw ↦
    (walk_sigma_fst_eq (c.takeUntil w (List.mem_of_mem_tail hw))).symm
  have hinj : Set.InjOn Sigma.snd (c.support.tail.toFinset : Set (Σ _ : Fin 2, Fin 3)) :=
    fun x hx y hy heq ↦ Sigma.ext
      ((hfst x (List.mem_toFinset.mp hx)).trans (hfst y (List.mem_toFinset.mp hy)).symm)
      (heq_of_eq heq)
  have hlen_le : c.length ≤ 3 := by
    have h1 := (List.toFinset_card_of_nodup hc.support_nodup).symm
    have h2 := (Finset.card_image_of_injOn hinj).symm
    have h3 : (c.support.tail.toFinset.image Sigma.snd).card ≤ 3 := by
      simpa using Finset.card_le_univ (c.support.tail.toFinset.image Sigma.snd)
    have htail : c.support.tail.length = c.length := by simp
    omega
  have hlen3 : c.length = 3 := le_antisymm hlen_le hc.three_le_length
  match c with
  | .cons h1 (.cons h2 (.cons h3 .nil)) =>
    rename_i u w
    rcases v with ⟨iv, av⟩; rcases u with ⟨iu, au⟩; rcases w with ⟨iw, aw⟩
    obtain ⟨rfl, h1a⟩ := (sigmaGraph_adj_mk (fun _ : Fin 2 ↦ pathGraph 3) av au).mp h1
    obtain ⟨rfl, h2a⟩ := (sigmaGraph_adj_mk (fun _ : Fin 2 ↦ pathGraph 3) au aw).mp h2
    obtain ⟨_, h3a⟩ := (sigmaGraph_adj_mk (fun _ : Fin 2 ↦ pathGraph 3) aw av).mp h3
    rw [pathGraph_adj] at h1a h2a h3a
    fin_cases av <;> fin_cases au <;> fin_cases aw <;> simp_all

private lemma c4_twoP3_free_join_one {U : Type*} [Fintype U] (Y : SimpleGraph U)
    [DecidableRel Y.Adj] (hdeg : ∀ u : U, Y.degree u ≤ 1) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free ((⊤ : SimpleGraph (Fin 1)).join Y) ∧
      (sigmaGraph fun _ : Fin 2 ↦ pathGraph 3).Free ((⊤ : SimpleGraph (Fin 1)).join Y) := by
  classical
  have hno2 : ∀ (v w₀ w₁ : U), w₀ ≠ w₁ → Y.Adj v w₀ → Y.Adj v w₁ → False :=
    fun v w₀ w₁ hne h0 h1 ↦ by
      have hsub : ({w₀, w₁} : Finset U) ⊆ Y.neighborFinset v := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hx0 | hx1
        · exact hx0 ▸ (Y.mem_neighborFinset v w₀).mpr h0
        · exact (Finset.mem_singleton.mp hx1) ▸ (Y.mem_neighborFinset v w₁).mpr h1
      have hc := (Finset.card_le_card hsub).trans
        ((Y.card_neighborFinset_eq_degree v).trans_le (hdeg v))
      rw [Finset.card_pair hne] at hc; omega
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · have hstep : ∀ (a b c : Fin 2 ⊕ Fin 2), (completeBipartiteGraph (Fin 2) (Fin 2)).Adj a b →
        (completeBipartiteGraph (Fin 2) (Fin 2)).Adj a c → b ≠ c →
        (f a).isRight → (f b).isRight → (f c).isRight → False :=
      fun a b c hab hac hbc ha hb hc ↦ by
        rcases ha' : f a with i | u; · simp [ha'] at ha
        rcases hb' : f b with i | w₀; · simp [hb'] at hb
        rcases hc' : f c with i | w₁; · simp [hc'] at hc
        have h0 : ((⊤ : SimpleGraph (Fin 1)).join Y).Adj (f a) (f b) := f.toHom.map_adj hab
        have h1 : ((⊤ : SimpleGraph (Fin 1)).join Y).Adj (f a) (f c) := f.toHom.map_adj hac
        rw [ha', hb', join_adj_inr] at h0; rw [ha', hc', join_adj_inr] at h1
        exact hno2 u w₀ w₁
          (fun h ↦ hbc (f.injective (hb'.trans (congrArg Sum.inr h) |>.trans hc'.symm))) h0 h1
    by_cases hex : ∃ x₀ : Fin 2 ⊕ Fin 2, f x₀ = .inl 0
    · obtain ⟨x₀, hx₀⟩ := hex
      have hnr : ∀ z, z ≠ x₀ → (f z).isRight := fun z hz ↦ by
        cases hz' : f z with
        | inl i => exact (hz (f.injective
            (hz'.trans (congrArg Sum.inl (Subsingleton.elim i 0)) |>.trans hx₀.symm))).elim
        | inr _ => rfl
      rcases x₀ with i₀ | j₀
      · exact hstep (.inl (1 - i₀)) (.inr 0) (.inr 1) (by simp) (by simp) (by decide)
          (hnr _ fun h ↦ by fin_cases i₀ <;> simp at h)
          (hnr _ fun h ↦ by simp at h) (hnr _ fun h ↦ by simp at h)
      · exact hstep (.inr (1 - j₀)) (.inl 0) (.inl 1) (by simp) (by simp) (by decide)
          (hnr _ fun h ↦ by fin_cases j₀ <;> simp at h)
          (hnr _ fun h ↦ by simp at h) (hnr _ fun h ↦ by simp at h)
    · have hnr : ∀ z, (f z).isRight := fun z ↦ by
        cases hz' : f z with
        | inl i => exact (hex ⟨z, hz'.trans (congrArg Sum.inl (Subsingleton.elim i 0))⟩).elim
        | inr _ => rfl
      exact hstep (.inl 0) (.inr 0) (.inr 1) (by simp) (by simp) (by decide)
        (hnr _) (hnr _) (hnr _)
  · have hcomp : ∀ i : Fin 2, (∀ j : Fin 3, (f ⟨i, j⟩).isRight) → False := fun i hi ↦ by
      cases h1 : f ⟨i, 1⟩ with
      | inl a => have := hi 1; simp [h1] at this
      | inr u =>
      cases h0 : f ⟨i, 0⟩ with
      | inl a => have := hi 0; simp [h0] at this
      | inr w₀ =>
      cases h2 : f ⟨i, 2⟩ with
      | inl a => have := hi 2; simp [h2] at this
      | inr w₂ =>
      have ha0 : ((⊤ : SimpleGraph (Fin 1)).join Y).Adj (f ⟨i, 1⟩) (f ⟨i, 0⟩) := f.toHom.map_adj
        (show (sigmaGraph fun _ : Fin 2 ↦ pathGraph 3).Adj ⟨i, 1⟩ ⟨i, 0⟩
          from ⟨rfl, by rw [pathGraph_adj]; right; rfl⟩)
      have ha2 : ((⊤ : SimpleGraph (Fin 1)).join Y).Adj (f ⟨i, 1⟩) (f ⟨i, 2⟩) := f.toHom.map_adj
        (show (sigmaGraph fun _ : Fin 2 ↦ pathGraph 3).Adj ⟨i, 1⟩ ⟨i, 2⟩
          from ⟨rfl, by rw [pathGraph_adj]; left; rfl⟩)
      rw [h1, h0, join_adj_inr] at ha0; rw [h1, h2, join_adj_inr] at ha2
      exact hno2 u w₀ w₂ (fun h ↦ by
        have hinj := f.injective ((h0.trans (congrArg Sum.inr h)).trans h2.symm)
        simp at hinj) ha0 ha2
    by_cases h0 : ∃ j : Fin 3, f ⟨0, j⟩ = .inl 0
    · obtain ⟨j, hj⟩ := h0
      refine hcomp 1 fun a ↦ ?_
      cases ha : f ⟨1, a⟩ with
      | inl s =>
        have hinj := f.injective
          ((ha.trans (congrArg Sum.inl (Subsingleton.elim s 0))).trans hj.symm)
        simp at hinj
      | inr _ => rfl
    · refine hcomp 0 fun a ↦ ?_
      cases ha : f ⟨0, a⟩ with
      | inl s => exact (h0 ⟨a, ha.trans (congrArg Sum.inl (Subsingleton.elim s 0))⟩).elim
      | inr _ => rfl

private lemma deg_le_one_of_c4_free_join_one {U : Type*} [Fintype U] (Y : SimpleGraph U)
    [DecidableRel Y.Adj]
    (hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).Free ((⊤ : SimpleGraph (Fin 1)).join Y))
    (u : U) : Y.degree u ≤ 1 := by
  by_contra! hgt
  rw [← Y.card_neighborFinset_eq_degree] at hgt
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp hgt
  have h0 : Y.Adj u a₀ := (Y.mem_neighborFinset u a₀).mp ha₀
  have h1 : Y.Adj u a₁ := (Y.mem_neighborFinset u a₁).mp ha₁
  let g : Fin 2 ⊕ Fin 2 → Fin 1 ⊕ U := fun
    | .inl 0 => .inl 0 | .inl 1 => .inr u | .inr 0 => .inr a₀ | .inr 1 => .inr a₁
  refine hfree ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ ?_⟩⟩
  · fin_cases x <;> fin_cases y <;> simp_all [g, h0.symm, h1.symm]
  · fin_cases x <;> fin_cases y <;> simp_all [g, hne.symm, h0.ne, h0.ne.symm, h1.ne, h1.ne.symm]

private lemma degree_pathGraph_two (j : Fin 2) : (pathGraph 2).degree j = 1 := by
  fin_cases j <;> decide

/-- **Case (f) non-vacuity witness (`k = 1, d = 1`)**: for
`ℱ = {toFinGraphSigma C₄, toFinGraphSigma (2 · P₃)}` and `X n = maximalUnion P₂ (n - 1)`,
all hypotheses of `spexFamily_case_f` hold simultaneously at `Q = 3 / 4`, `d = 1`, `B_d = 1`,
yielding `SPEXFamily n ℱ ⊆ EXContains n (K₁ + \overline{K_{n - 1}}) ℱ` eventually. -/
theorem case_f_c4_witness :
    let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
      {toFinGraphSigma (completeBipartiteGraph (Fin 2) (Fin 2)),
       toFinGraphSigma (sigmaGraph fun _ : Fin 2 ↦ pathGraph 3)}
    let X : ∀ n : ℕ, SimpleGraph (Fin (n - 1)) := fun n ↦ maximalUnion (pathGraph 2) (n - 1)
    ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    (¬ FamilyFree ℱ (completeBipartiteGraph (Fin 2) ℕ)) ∧
    ℱ.Finite ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ℱ
        ((⊤ : SimpleGraph (Fin 1)).join (X n))) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ (3 / 4 : ℝ) * (n : ℝ) + 0) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact {u : Fin (n - 1) | (X n).degree u ≠ 1}.ncard) ≤ 1) ∧
    (¬ FamilyFree ℱ (infiniteJoinStars 1 1)) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      SPEXFamily n ℱ ⊆
        EXContains n ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin (n - 1)))) ℱ) := by
  intro ℱ X
  let C4 := completeBipartiteGraph (Fin 2) (Fin 2)
  let twoP3 := sigmaGraph fun _ : Fin 2 ↦ pathGraph 3
  have hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    isBigO_of_eventually_le_linear (exFamily · ℱ) ⟨4, Filter.Eventually.of_forall fun n ↦ by
      have hle : exFamily n ℱ ≤ 4 * n := exFamily_le_iff.mpr fun G _ hG ↦ by
        have ht := (free_toFinGraphSigma_iff twoP3 G).mp
          (hG _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        simpa [Fintype.card_fin] using isAcyclic_twoP3.card_edgeFinset_le_of_free
          (by decide : 2 ≤ Fintype.card (Σ _ : Fin 2, Fin 3)) ht
      exact_mod_cast hle⟩
  have hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin 2) ℕ) := fun hfree ↦
    (familyFree_iff.mp hfree) (toFinGraphSigma C4) (Set.mem_insert _ _)
      ((isContained_toFinGraphSigma_iff C4 _).mpr ⟨⟨⟨Sum.map id Fin.val, fun {x y} hxy ↦ by
        dsimp only [C4] at hxy; rcases x with a | b <;> rcases y with a' | b' <;> simp_all⟩,
        Function.injective_id.sumMap Fin.val_injective⟩⟩)
  have hfin : ℱ.Finite := (Set.finite_singleton _).insert _
  have hp2_deg : (pathGraph 2).maxDegree ≤ 1 :=
    (pathGraph 2).maxDegree_le_of_forall_degree_le 1 fun i ↦ by
      have := (pathGraph 2).degree_lt_card_verts i; rw [Fintype.card_fin] at this; omega
  have hp2_e : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hX_e' : ∀ n : ℕ, (X n).edgeFinset.card = (n - 1) / 2 := fun n ↦ by
    rw [card_edgeFinset_maximalUnion (by omega : 1 ≤ 2) (pathGraph 2) (n - 1), hp2_e, mul_one]
  have hX_e : ∀ n : ℕ, (by classical exact (X n).edgeFinset.card) = (n - 1) / 2 := fun n ↦ by
    convert hX_e' n
  have hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ℱ
        ((⊤ : SimpleGraph (Fin 1)).join (X n)) := by
    classical
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    let J := (⊤ : SimpleGraph (Fin 1)).join (X n)
    have hX_deg : ∀ u : Fin (n - 1), (X n).degree u ≤ 1 := fun u ↦
      ((X n).degree_le_maxDegree u).trans
        ((maxDegree_maximalUnion_le (pathGraph 2) _).trans hp2_deg)
    obtain ⟨hC4_J, h2P3_J⟩ := c4_twoP3_free_join_one (X n) hX_deg
    have hJ_free : FamilyFree ℱ J := by
      rintro F (rfl | rfl)
      · exact (free_toFinGraphSigma_iff C4 J).mpr hC4_J
      · exact (free_toFinGraphSigma_iff twoP3 J).mpr h2P3_J
    have hcard : Fintype.card (Fin 1 ⊕ Fin (n - 1)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hEX_le : exContains n (completeBipartiteGraph (Fin 1) (Fin (n - 1))) ℱ ≤
        (n - 1) + (n - 1) / 2 := by
      rw [exContains_def, Finset.sup_le_iff]; intro G hG
      obtain ⟨⟨f⟩, hG_free⟩ := (Finset.mem_filter.mp hG).2
      let eqv : Fin 1 ⊕ Fin (n - 1) ≃ Fin n := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨f.injective, hcard.trans (Fintype.card_fin n).symm⟩)
      let G' := G.comap eqv; let isoG : G' ≃g G := Iso.comap eqv G; let Y' := G'.comap Sum.inr
      have hG'_eq : G' = (⊤ : SimpleGraph (Fin 1)).join Y' := by
        ext (a | b) (a' | b')
        · simp [Subsingleton.elim a a']
        · exact ⟨fun _ ↦ trivial, fun _ ↦ f.toHom.map_adj (by simp)⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ f.toHom.map_adj (by simp)⟩
        · rfl
      have hC4_Y' : C4.Free ((⊤ : SimpleGraph (Fin 1)).join Y') := by
        rw [← hG'_eq]
        exact (free_toFinGraphSigma_iff C4 G').mp
          ((isoG.familyFree_iff.mpr hG_free) (toFinGraphSigma C4) (Set.mem_insert _ _))
      have hY'_deg := deg_le_one_of_c4_free_join_one Y' hC4_Y'
      have hY'_hs : 2 * Y'.edgeFinset.card ≤ n - 1 := by
        have := Y'.sum_degrees_eq_twice_card_edges
        have hsum : ∑ u : Fin (n - 1), Y'.degree u ≤ ∑ _u : Fin (n - 1), 1 :=
          Finset.sum_le_sum fun u _ ↦ hY'_deg u
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
        omega
      let hiso' : G' ≃g (⊤ : SimpleGraph (Fin 1)).join Y' :=
        ⟨Equiv.refl _, fun {x y} ↦ by rw [hG'_eq]; rfl⟩
      rw [SimpleGraph.Iso.card_edgeFinset_eq (isoG.symm.trans hiso'), card_edgeFinset_join_top_eq]
      simp only [show Nat.choose 1 2 = 0 by decide, zero_add, one_mul]; omega
    have hsub : completeBipartiteGraph (Fin 1) (Fin (n - 1)) ⊑ J :=
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top 1 _)⟩
    have hle1 := card_edgeFinset_le_exContains_of_fintype hsub hJ_free
    dsimp only [J] at hle1
    rw [hcard, card_edgeFinset_join_top_eq, hX_e' n] at hle1
    refine isGraphInEXContains_iff.mpr ⟨hsub, hJ_free, ?_⟩
    rw [hcard, card_edgeFinset_join_top_eq, hX_e' n]
    simp only [show Nat.choose 1 2 = 0 by decide, zero_add, one_mul] at hEX_le hle1 ⊢
    omega
  have hX_edges : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ (3 / 4 : ℝ) * (n : ℝ) + 0 :=
    Filter.Eventually.of_forall fun n ↦ by
      rw [hX_e n, add_zero]
      have hdiv : (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : 2 * ((n - 1) / 2) ≤ n)
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hX_deg : ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact {u : Fin (n - 1) | (X n).degree u ≠ 1}.ncard) ≤ 1 :=
    Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ by
      classical
      have hsub : {u : Fin (n - 1) | (X n).degree u ≠ 1} ⊆ {⟨n - 2, by omega⟩} := fun u hu ↦ by
        simp only [Set.mem_ofPred_eq] at hu
        by_contra hu_ne
        have hu_lt : u.val / 2 < (n - 1) / 2 := by
          have := u.isLt
          have hne_val : u.val ≠ n - 2 := fun h ↦ hu_ne (Set.mem_singleton_iff.mpr (Fin.ext h))
          omega
        let hiso := maximalUnionIsoSumSigma (by omega : 1 ≤ 2) (pathGraph 2) (n - 1)
        have hdeg_eq : (X n).degree u = 1 := by
          rw [← hiso.degree_eq u]
          have himg : hiso u = .inl ⟨⟨u.val / 2, hu_lt⟩, ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩⟩ :=
            maximalUnionIsoSumSigma_apply_lt (by omega : 1 ≤ 2) (pathGraph 2) u hu_lt
          rw [himg, degree_sum_inl, degree_sigmaGraph]
          convert degree_pathGraph_two ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩
        exact hu hdeg_eq
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)⟩
  have hnot_stars : ¬ FamilyFree ℱ (infiniteJoinStars 1 1) := by
    intro hfree
    let rot : Fin 3 → Fin 3 := ![1, 0, 2]
    refine (familyFree_iff.mp hfree) (toFinGraphSigma twoP3)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      ((isContained_toFinGraphSigma_iff twoP3 _).mpr ⟨⟨⟨fun ⟨i, j⟩ ↦ .inr ⟨i.val, rot j⟩,
        fun {p q} hpq ↦ by
          rcases p with ⟨ip, jp⟩; rcases q with ⟨iq, jq⟩
          obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk (fun _ : Fin 2 ↦ pathGraph 3) jp jq).mp hpq
          rw [infiniteJoinStars_def, join_adj_inr, sigmaGraph_adj_mk_mk, starGraph_adj]
          rw [pathGraph_adj] at hadj; fin_cases jp <;> fin_cases jq <;> simp_all [rot]⟩,
        fun ⟨ip, jp⟩ ⟨iq, jq⟩ heq ↦ by
          have heq' : (⟨ip.val, rot jp⟩ : Σ _ : ℕ, Fin 3) = ⟨iq.val, rot jq⟩ :=
            Sum.inr.inj heq
          obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp heq'
          obtain rfl : ip = iq := Fin.ext h1
          have hrot : rot jp = rot jq := eq_of_heq h2
          fin_cases jp <;> fin_cases jq <;> simp_all [rot]⟩⟩)
  exact ⟨hex, hnot_bip, hfin, hEX, hX_edges, hX_deg, hnot_stars,
    spexFamily_case_f (by omega : 1 ≤ 1) hex hnot_bip hfin X hEX (le_refl (3 / 4))
      ⟨0, hX_edges.mono fun n hn ↦ by convert hn⟩ 1
      ⟨1, hX_deg.mono fun n hn ↦ by convert hn⟩ hnot_stars⟩

end Papers.arxiv_2401_07266
