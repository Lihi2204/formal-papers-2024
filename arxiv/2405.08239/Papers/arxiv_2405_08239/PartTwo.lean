module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   Accumulate", arXiv:2405.08239, https://arxiv.org/abs/2405.08239, DOI:
   https://doi.org/10.1093/imrn/rnae289. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08239.PartOne

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Turán Density Bounds for $k$-Uniform Zycles (Part II)

Formalization of Section 3.2 (Part II) of David Conlon and Bjarne Schülke, *Hypergraphs Accumulate*
(`arXiv:2405.08239`):

1. **Zycle homomorphism extraction (`exists_zycle_isHom_of_density_gt`)**: for every integer $k
  \ge 3$
   and $\varepsilon > 0$, choosing $t \ge k$ sufficiently large with $\binom{t}{k} / t^k$ close to
   $1 / k!$ and setting $M := \binom{t}{k - 1}!$, every $k$-graph $H$ on `Fin t` with at least
   $(\alpha^{(k)} + \varepsilon)\binom{t}{k}$ edges blows up to a $k$-graph $H_* = B(H, m)$ of
   density above $\alpha^{(k)} + \varepsilon / 2 > \pi(L^{(k)}_{\binom{t}{k - 1} + 1})$, hence
   contains a copy of $L^{(k)}_{\binom{t}{k - 1} + 1}$. By the pigeonhole principle on the
   $(k - 1)$-element projections of its rungs into `Fin t`, two rungs share the same image,
   yielding a homomorphism $Z^{(k)}_d \to H$ for some $2 \le d \le \binom{t}{k - 1}$, which
   lifts by cycling (`zycle_isHom_of_dvd`) to a homomorphism $Z^{(k)}_M \to H$.
2. **Upper bound for long zycles (`singleTuranDensity_zycle_le_alpha_add`)**: homomorphism-freeness
   gives $\pi(Z^{(k)}_M) = \pi_{\mathrm{hom}}(Z^{(k)}_M) \le \alpha^{(k)} + \varepsilon$.
3. **Lower bound for all zycles and family Turán density (`alpha_le_singleTuranDensity_zycle`,
   `turanDensity_zycleFamily_eq_alpha`)**: since every ladder $L^{(k)}_{n + 1}$ maps
   homomorphically into every zycle $Z^{(k)}_\ell$ ($\ell \ge 2$), we have
   $\alpha^{(k)} \le \pi(Z^{(k)}_\ell)$ for all $\ell \ge 2$, and the Turán density of the
   infinite family $\mathcal{Z}^{(k)} = \{Z^{(k)}_\ell : \ell \ge 2\}$ equals $\alpha^{(k)}$.

## Main declarations

- `Papers.arxiv_2405_08239.exists_zycle_isHom_of_density_gt`
- `Papers.arxiv_2405_08239.singleTuranDensity_zycle_le_alpha_add`
- `Papers.arxiv_2405_08239.alpha_le_singleTuranDensity_zycle`
- `Papers.arxiv_2405_08239.turanDensity_zycleFamily_eq_alpha`

## Source correspondence

- `main.tex` (Section 3.2, lines 630–652): blow-up ladder
  extraction, pigeonhole zycle homomorphism $Z^{(k)}_{\binom{t}{k - 1}!} \to H$, sandwich
  $\alpha^{(k)} \le \pi(Z^{(k)}_{\binom{t}{k - 1}!}) = \pi_{\mathrm{hom}}(Z^{(k)}_{\binom{t}{k
    - 1}!}) \le \alpha^{(k)} + \varepsilon$,
  and $\pi(\mathcal{Z}^{(k)}) = \alpha^{(k)}$.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2405_08239

/-! ### 1. Pigeonhole extraction of a zycle homomorphism from a blown-up ladder -/

section ZycleExtraction

/-- If `ladder hk1 (t.choose (k - 1) + 1)` embeds into `H.uniformBlowup m` for a $k$-graph `H` on
`Fin t` (`3 ≤ k`, `k ≤ t`), then there exists a homomorphism from `zycle hk1 _` of length
`M = (t.choose (k - 1)).factorial` into `H`. -/
private lemma exists_zycle_isHom_of_ladder_embeds_blowup {k t m : ℕ} (hk : 3 ≤ k)
    {H : UniformHypergraph k (Fin t)}
    (hemb : (ladder (by omega : 1 ≤ k) (t.choose (k - 1) + 1)).Embeds (H.uniformBlowup m)) :
    ∃ (hM : 2 ≤ (t.choose (k - 1)).factorial),
      ∃ ψ : ZycleVertex k (t.choose (k - 1)).factorial → Fin t,
        (zycle (by omega : 1 ≤ k) hM).IsHom H ψ := by
  classical
  have hk1 : 1 ≤ k := by omega
  let L : ℕ := t.choose (k - 1) + 1
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  have hφ_hom : (ladder hk1 L).IsHom (H.uniformBlowup m) φ := (isEmbed_iff.mp hφ).2
  let f : Fin t × Fin m → Fin t := Prod.fst
  -- Project each rung `i : Fin L` into `Fin t`.
  let projRung (i : Fin L) : Finset (Fin t) :=
    (ladderRung k L i).image (f ∘ φ)
  -- Each projected rung `projRung i` has cardinality `k - 1`.
  have hprojRung_card : ∀ i : Fin L, #(projRung i) = k - 1 := by
    intro i
    obtain ⟨w, hw_not, hw_edge⟩ : ∃ w : LadderVertex k L,
        w ∉ ladderRung k L i ∧ insert w (ladderRung k L i) ∈ (ladder hk1 L).edges := by
      by_cases hlt : i.1 + 1 < L
      · let j₀ : Fin (k - 1) := ⟨0, by omega⟩
        refine ⟨Sum.inl (⟨i.1 + 1, hlt⟩, j₀), ?_,
          (mem_edges_ladder_iff hk1).mpr (Or.inl ⟨i, hlt, j₀, rfl⟩)⟩
        rw [mem_ladderRung_iff]; rintro ⟨_, hEq⟩
        have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1; dsimp at this; omega
      · have hi_last : i = ⟨L - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ :=
          Fin.ext (by dsimp [L] at hlt ⊢; omega)
        refine ⟨Sum.inr (), ?_, ?_⟩
        · rw [mem_ladderRung_iff]; rintro ⟨_, hEq⟩; exact Sum.inl_ne_inr hEq
        · rw [hi_last]; exact (mem_edges_ladder_iff hk1).mpr (Or.inr ⟨by omega, rfl⟩)
    have himg_edge : (insert w (ladderRung k L i)).image φ ∈ (H.uniformBlowup m).edges :=
      isHom_iff.mp hφ_hom _ hw_edge
    have hfst_card : #(((insert w (ladderRung k L i)).image φ).image Prod.fst) = k :=
      H.edge_card _ (mem_edges_uniformBlowup_iff.mp himg_edge).2
    rw [image_image] at hfst_card
    have hsrc_card : #(insert w (ladderRung k L i)) = k :=
      (ladder hk1 L).edge_card _ hw_edge
    have hinjOn : Set.InjOn (f ∘ φ)
        ((insert w (ladderRung k L i) : Finset (LadderVertex k L)) : Set (LadderVertex k L)) :=
      Finset.card_image_iff.mp (hfst_card.trans hsrc_card.symm)
    have hinjOn_rung : Set.InjOn (f ∘ φ)
        ((ladderRung k L i : Finset (LadderVertex k L)) : Set (LadderVertex k L)) :=
      hinjOn.mono (coe_subset.mpr (subset_insert _ _))
    dsimp only [projRung]
    rw [card_image_of_injOn hinjOn_rung, card_ladderRung]
  -- Apply pigeonhole across `i : Fin L` (`L = t.choose (k - 1) + 1`) into `(univ : Finset (Fin
  -- t)).powersetCard (k - 1)`.
  have hmaps : ∀ i ∈ (univ : Finset (Fin L)),
      projRung i ∈ (univ : Finset (Fin t)).powersetCard (k - 1) := fun i _ ↦
    mem_powersetCard.mpr ⟨subset_univ _, hprojRung_card i⟩
  have hcard_lt : #((univ : Finset (Fin t)).powersetCard (k - 1)) < #(univ : Finset (Fin L)) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, card_univ, Fintype.card_fin]
    dsimp [L]; omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps with ⟨a, -, b, -, hab_ne,
    hproj_eq⟩
  -- Order the two matching rungs so `i₁.1 < i₂.1`.
  obtain ⟨i₁, i₂, hi_lt, hS_eq⟩ :
      ∃ i₁ i₂ : Fin L, i₁.1 < i₂.1 ∧ projRung i₁ = projRung i₂ := by
    have hval_ne : a.1 ≠ b.1 := fun h ↦ hab_ne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with h1 | h2
    · exact ⟨a, b, h1, hproj_eq⟩
    · exact ⟨b, a, h2, hproj_eq.symm⟩
  -- Adjacent rungs cannot have equal projections (`i₂.1 ≠ i₁.1 + 1`), so `2 ≤ d := i₂.1 - i₁.1`.
  have hd_ge : 2 ≤ i₂.1 - i₁.1 := by
    by_contra hlt2
    have hi2_eq : i₂.1 = i₁.1 + 1 := by omega
    let j₀ : Fin (k - 1) := ⟨0, by omega⟩
    have hedge : insert (Sum.inl (i₂, j₀)) (ladderRung k L i₁) ∈ (ladder hk1 L).edges := by
      have hsucc_lt : i₁.1 + 1 < L := by omega
      have hi2_fin : i₂ = ⟨i₁.1 + 1, hsucc_lt⟩ := Fin.ext hi2_eq
      rw [hi2_fin]
      exact (mem_edges_ladder_iff hk1).mpr (Or.inl ⟨i₁, hsucc_lt, j₀, rfl⟩)
    have himg_edge : (insert (Sum.inl (i₂, j₀)) (ladderRung k L i₁)).image φ ∈
        (H.uniformBlowup m).edges := isHom_iff.mp hφ_hom _ hedge
    have hfst_card :
        #(((insert (Sum.inl (i₂, j₀)) (ladderRung k L i₁)).image φ).image Prod.fst) = k :=
      H.edge_card _ (mem_edges_uniformBlowup_iff.mp himg_edge).2
    rw [image_image, image_insert] at hfst_card
    have hmem_S₂ : f (φ (Sum.inl (i₂, j₀))) ∈ projRung i₂ :=
      mem_image_of_mem (f ∘ φ) (mem_ladderRung_iff.mpr ⟨j₀, rfl⟩)
    have hmem_S₁ : f (φ (Sum.inl (i₂, j₀))) ∈ projRung i₁ := hS_eq ▸ hmem_S₂
    have hinsert_eq : insert (f (φ (Sum.inl (i₂, j₀)))) (projRung i₁) = projRung i₁ :=
      insert_eq_of_mem hmem_S₁
    change #(insert (f (φ (Sum.inl (i₂, j₀)))) (projRung i₁)) = k at hfst_card
    rw [hinsert_eq, hprojRung_card i₁] at hfst_card
    omega
  -- Define `ψ₀ : ZycleVertex k d → Fin t` along rungs `i₁, i₁ + 1, ..., i₂ - 1`.
  let d : ℕ := i₂.1 - i₁.1
  have hd : 2 ≤ d := hd_ge
  let ψ₀ : ZycleVertex k d → Fin t := fun p ↦
    f (φ (Sum.inl (⟨i₁.1 + p.1.1, by omega⟩, p.2)))
  have hψ₀_hom : (zycle hk1 hd).IsHom H ψ₀ := by
    refine isHom_iff.mpr fun e he ↦ ?_
    rcases (mem_edges_zycle_iff hk1 hd).mp he with ⟨r, j, rfl⟩
    have hrung_eq : (zycleRung k d r).image ψ₀ = projRung ⟨i₁.1 + r.1, by omega⟩ := by
      dsimp only [projRung]
      rw [zycleRung_def, ladderRung_def, image_image, image_image]; rfl
    rw [image_insert, hrung_eq]
    by_cases hr_last : r.1 + 1 < d
    · -- Internal step `r + 1 < d`: `(zycleNext hd r).1 = r.1 + 1`.
      have hnext_val : (zycleNext hd r).1 = r.1 + 1 := by
        rw [val_zycleNext]; exact Nat.mod_eq_of_lt hr_last
      have hψ₀_next : ψ₀ (zycleNext hd r, j) =
          f (φ (Sum.inl (⟨i₁.1 + r.1 + 1, by omega⟩, j))) := by
        dsimp [ψ₀]
        have hfin : (⟨i₁.1 + (zycleNext hd r).1, by omega⟩ : Fin L) =
            ⟨i₁.1 + r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
      rw [hψ₀_next]
      let i_cur : Fin L := ⟨i₁.1 + r.1, by omega⟩
      have hedge : insert (Sum.inl (⟨i_cur.1 + 1, by dsimp [i_cur]; omega⟩, j))
          (ladderRung k L i_cur) ∈ (ladder hk1 L).edges :=
        (mem_edges_ladder_iff hk1).mpr
          (Or.inl ⟨i_cur, show i_cur.1 + 1 < L by dsimp [i_cur]; omega, j, rfl⟩)
      have himg_edge := isHom_iff.mp hφ_hom _ hedge
      have hhom_fst := isHom_iff.mp (isHom_fst_uniformBlowup H m) _ himg_edge
      rw [image_image, image_insert] at hhom_fst
      exact hhom_fst
    · -- Wrap-around step `r.1 + 1 = d`: `(zycleNext hd r).1 = 0`, landing in `projRung i₁ =
      -- projRung i₂`.
      have hr_eq : r.1 + 1 = d := by omega
      have hnext_val : (zycleNext hd r).1 = 0 := by
        rw [val_zycleNext, hr_eq, Nat.mod_self]
      have hψ₀_next : ψ₀ (zycleNext hd r, j) = f (φ (Sum.inl (i₁, j))) := by
        dsimp [ψ₀]
        have hfin : (⟨i₁.1 + (zycleNext hd r).1, by omega⟩ : Fin L) = i₁ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
      have hmem_S₂ : f (φ (Sum.inl (i₁, j))) ∈ projRung i₂ :=
        hS_eq ▸ mem_image_of_mem (f ∘ φ) (mem_ladderRung_iff.mpr ⟨j, rfl⟩)
      rcases mem_image.mp hmem_S₂ with ⟨u, huR₂, hu_eq⟩
      rcases mem_ladderRung_iff.mp huR₂ with ⟨j', rfl⟩
      rw [hψ₀_next, ← hu_eq]
      let i_cur : Fin L := ⟨i₁.1 + r.1, by omega⟩
      have hsucc_eq : (⟨i_cur.1 + 1, by dsimp [i_cur]; omega⟩ : Fin L) = i₂ :=
        Fin.ext (by dsimp [i_cur, d] at hr_eq ⊢; omega)
      have hedge : insert (Sum.inl (i₂, j')) (ladderRung k L i_cur) ∈ (ladder hk1 L).edges := by
        rw [← hsucc_eq]
        exact (mem_edges_ladder_iff hk1).mpr
          (Or.inl ⟨i_cur, show i_cur.1 + 1 < L by dsimp [i_cur]; omega, j', rfl⟩)
      have himg_edge := isHom_iff.mp hφ_hom _ hedge
      have hhom_fst := isHom_iff.mp (isHom_fst_uniformBlowup H m) _ himg_edge
      rw [image_image, image_insert] at hhom_fst
      exact hhom_fst
  -- Cycle `Z^{(k)}_M → Z^{(k)}_d` since `d ≤ t.choose (k - 1)`, so `d ∣ M = (t.choose (k - 1))!`.
  let M : ℕ := (t.choose (k - 1)).factorial
  have hi2_lt : i₂.1 < L := i₂.2
  have hd_le : d ≤ t.choose (k - 1) := by dsimp [d, L] at hi2_lt ⊢; omega
  have hd_dvd : d ∣ M := Nat.dvd_factorial (by omega : 0 < d) hd_le
  have hM_ge : 2 ≤ M := le_trans hd (Nat.le_of_dvd (Nat.factorial_pos _) hd_dvd)
  exact ⟨hM_ge, ψ₀ ∘ (fun p ↦ (⟨p.1.1 % d, Nat.mod_lt _ (by omega)⟩, p.2)),
    hψ₀_hom.comp (zycle_isHom_of_dvd hk1 hd hM_ge hd_dvd)⟩

/-- **Part II (zycle homomorphism threshold)**: for every integer $k \ge 3$ and every
$\varepsilon > 0$, there exists $t \ge k$ such that for $M := \binom{t}{k - 1}!$ ($2 \le M$), every
$k$-graph $H$ on `Fin t` with `#H.edges ≥ (α^{(k)} + ε) * t.choose k` admits a homomorphism
$Z^{(k)}_M \to H$. -/
theorem exists_zycle_isHom_of_density_gt {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, k ≤ t ∧ ∃ (hM : 2 ≤ (t.choose (k - 1)).factorial),
      ∀ H : UniformHypergraph k (Fin t),
        (alpha (by omega : 1 ≤ k) + ε) * (t.choose k : ℝ) ≤ (#H.edges : ℝ) →
        ∃ ψ : ZycleVertex k (t.choose (k - 1)).factorial → Fin t,
          (zycle (by omega : 1 ≤ k) hM).IsHom H ψ := by
  have hk1 : 1 ≤ k := by omega
  let α : ℝ := alpha hk1
  have hα_pos : 0 < α := alpha_pos hk
  -- Choose `t ≥ k` large enough so `(α + ε) * (k! * t.choose k / t ^ k) ≥ α + ε / 2`.
  let η_t : ℝ := (ε / 2) / (α + ε)
  have hη_t : 0 < η_t := by positivity
  rcases Metric.tendsto_atTop.mp (tendsto_factorial_mul_choose_div_pow k) η_t hη_t with ⟨T₀, hT₀⟩
  let t : ℕ := max T₀ k
  have htT₀ : T₀ ≤ t := le_max_left _ _
  have hkt : k ≤ t := le_max_right _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_t := hT₀ t htT₀
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist_t
  have hratio_ge : 1 - η_t ≤ (k.factorial : ℝ) * (t.choose k : ℝ) / (t : ℝ) ^ k := by
    linarith [hdist_t.2]
  have hcoef_ge : α + ε / 2 ≤ (α + ε) * ((k.factorial : ℝ) * (t.choose k : ℝ) / (t : ℝ) ^ k) := by
    have hαε_pos : 0 < α + ε := by positivity
    calc α + ε / 2
        = (α + ε) * (1 - η_t) := by dsimp [η_t]; field_simp [hαε_pos.ne']; ring
      _ ≤ (α + ε) * ((k.factorial : ℝ) * (t.choose k : ℝ) / (t : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hratio_ge hαε_pos.le
  -- Set `L := t.choose (k - 1) + 1`, so `π(L^{(k)}_L) < α`, and apply supersaturation to
  -- `L^{(k)}_L`.
  let L : ℕ := t.choose (k - 1) + 1
  have hL_lt_α : singleTuranDensity (ladder hk1 L) < α :=
    singleTuranDensity_ladder_lt_alpha hk (t.choose (k - 1))
  rcases exists_supersaturation_single.{0} (ladder hk1 L) (half_pos hε) with ⟨δ_sup, hδ_sup,
    N₀, hsup⟩
  let m : ℕ := max N₀ 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hN_ge : N₀ ≤ Fintype.card (Fin t × Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc N₀ = 1 * N₀ := (one_mul N₀).symm
      _ ≤ t * m := Nat.mul_le_mul (by omega) (le_max_left _ _)
  -- Verify `2 ≤ (t.choose (k - 1)).factorial` (since `k ≤ t` and `3 ≤ k`, `2 ≤ t.choose (k - 1)`).
  have hchoose_ge2 : 2 ≤ t.choose (k - 1) := by
    calc 2 ≤ 3 := by norm_num
      _ ≤ k := hk
      _ = k.choose 1 := (Nat.choose_one_right k).symm
      _ = k.choose (k - 1) := by
          rw [← Nat.choose_symm (by omega : k - 1 ≤ k)]; congr 1; omega
      _ ≤ t.choose (k - 1) := Nat.choose_le_choose (k - 1) hkt
  have hM : 2 ≤ (t.choose (k - 1)).factorial :=
    le_trans hchoose_ge2 (Nat.self_le_factorial _)
  refine ⟨t, hkt, hM, fun H hH_edges ↦ ?_⟩
  let H_star := H.uniformBlowup m
  have hcard_star : Fintype.card (Fin t × Fin m) = t * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hchoose_star_le : ((t * m).choose k : ℝ) ≤ ((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ) := by
    have hnat : (t * m).choose k * k.factorial ≤ (t * m) ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (t * m) k
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [le_div_iff₀ hkfac_pos]
    exact_mod_cast hnat
  have hH_star_edges :
      (singleTuranDensity (ladder hk1 L) + ε / 2) *
        ((Fintype.card (Fin t × Fin m)).choose k : ℝ) ≤ (#H_star.edges : ℝ) := by
    rw [hcard_star]
    have h1 : (singleTuranDensity (ladder hk1 L) + ε / 2) * ((t * m).choose k : ℝ) ≤
        (α + ε / 2) * (((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) := by
      have hαε2_pos : 0 ≤ α + ε / 2 := by positivity
      calc (singleTuranDensity (ladder hk1 L) + ε / 2) * ((t * m).choose k : ℝ)
          ≤ (α + ε / 2) * ((t * m).choose k : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ (α + ε / 2) * (((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hchoose_star_le hαε2_pos
    have h2 : (α + ε / 2) * (((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ)) ≤
        (#H.edges : ℝ) * (m : ℝ) ^ k := by
      have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have ht_pow_pos : (0 : ℝ) < (t : ℝ) ^ k := pow_pos ht_pos k
      have hm_pow_nonneg : 0 ≤ (m : ℝ) ^ k := pow_nonneg hm_pos.le k
      have hid : ((t : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ) =
          (t : ℝ) ^ k / (k.factorial : ℝ) * (m : ℝ) ^ k := by
        rw [mul_pow]; ring
      rw [hid, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hm_pow_nonneg
      calc (α + ε / 2) * ((t : ℝ) ^ k / (k.factorial : ℝ))
          ≤ ((α + ε) * ((k.factorial : ℝ) * (t.choose k : ℝ) / (t : ℝ) ^ k)) *
              ((t : ℝ) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
        _ = (α + ε) * (t.choose k : ℝ) := by
            field_simp [hkfac_pos.ne', ht_pow_pos.ne']
        _ ≤ (#H.edges : ℝ) := hH_edges
    have h3 : (#H_star.edges : ℝ) = (#H.edges : ℝ) * (m : ℝ) ^ k := by
      dsimp [H_star]; rw [card_edges_uniformBlowup, Nat.cast_mul, Nat.cast_pow]
    linarith
  have hcopy_pos : 0 < #((ladder hk1 L).copiesIn H_star) := by
    have hlo := (hsup H_star hN_ge hH_star_edges).1
    have hN_pos : (0 : ℝ) < (Fintype.card (Fin t × Fin m) : ℝ) := by
      rw [hcard_star, Nat.cast_mul]; positivity
    have hrhs_pos : 0 < δ_sup * (Fintype.card (Fin t × Fin m) : ℝ) ^
        Fintype.card (LadderVertex k L) := by positivity
    exact Nat.cast_pos.mp (lt_of_lt_of_le hrhs_pos hlo)
  have hemb_star : (ladder hk1 L).Embeds H_star :=
    copiesIn_nonempty_iff_embeds.mp (Finset.card_pos.mp hcopy_pos)
  rcases exists_zycle_isHom_of_ladder_embeds_blowup hk hemb_star with ⟨_, ψ, hψ⟩
  exact ⟨ψ, hψ⟩

end ZycleExtraction

/-! ### 2. Sandwich bounds $\alpha^{(k)} \le \pi(Z^{(k)}_M) \le \alpha^{(k)} + \varepsilon$ and
  $\pi(\mathcal{Z}^{(k)}) = \alpha^{(k)}$ -/

section ZycleBounds

private lemma turanDensity_le_of_forall_isFree {k : ℕ}
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    (hfree : ∀ {m : ℕ} {H : UniformHypergraph k (Fin m)}, H.IsFree ℱ₂ → H.IsFree ℱ₁) :
    turanDensity k ℱ₂ ≤ turanDensity k ℱ₁ := by
  rw [turanDensity_def k ℱ₁]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ fun _ ⟨m, hkm, h⟩ ↦ h ▸ ?_
  have hnum_le : turanNumber k ℱ₂ m ≤ turanNumber k ℱ₁ m := by
    rw [turanNumber_def, turanNumber_def]
    exact Finset.sup_mono fun _ hG ↦
      mem_freeHypergraphs_iff.mpr (hfree (mem_freeHypergraphs_iff.mp hG))
  exact (turanDensity_le_turanNumber_div_choose ℱ₂ hkm).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) (by positivity))

/-- **Part II (upper bound for long zycles)**: for every integer $k \ge 3$ and every
$\varepsilon > 0$, there exists $M \ge 2$ (specifically $M = \binom{t}{k - 1}!$) such that
$\pi(Z^{(k)}_M) \le \alpha^{(k)} + \varepsilon$. -/
theorem singleTuranDensity_zycle_le_alpha_add {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 2 ≤ M),
      singleTuranDensity (zycle (by omega : 1 ≤ k) hM) ≤ alpha (by omega : 1 ≤ k) + ε := by
  have hk1 : 1 ≤ k := by omega
  rcases exists_zycle_isHom_of_density_gt hk hε with ⟨t, hkt, hM, hhom⟩
  let M : ℕ := (t.choose (k - 1)).factorial
  let Z := zycle hk1 hM
  have hnum_le : (homTuranNumber Z t : ℝ) ≤ (alpha hk1 + ε) * (t.choose k : ℝ) := by
    rw [homTuranNumber_def, turanNumber_def]
    have hnat_le :
        (freeHypergraphs k (homQuotientFamily Z) t).sup (fun H ↦ #H.edges) ≤
          Nat.floor ((alpha hk1 + ε) * (t.choose k : ℝ)) := by
      refine Finset.sup_le fun H hH ↦ ?_
      rw [mem_freeHypergraphs_iff, isFree_homQuotientFamily_iff_isHomFree] at hH
      have hlt : (#H.edges : ℝ) < (alpha hk1 + ε) * (t.choose k : ℝ) := by
        by_contra hge; push Not at hge
        rcases hhom H hge with ⟨ψ, hψ⟩
        exact isHomFree_iff.mp hH ψ hψ
      exact Nat.le_floor hlt.le
    have hnonneg : 0 ≤ (alpha hk1 + ε) * (t.choose k : ℝ) := by
      have := (alpha_pos hk).le; positivity
    exact (Nat.cast_le.mpr hnat_le).trans (Nat.floor_le hnonneg)
  have hchoose_pos : (0 : ℝ) < (t.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkt)
  refine ⟨M, hM, ?_⟩
  calc singleTuranDensity Z
      = homTuranDensity Z := (homTuranDensity_eq_singleTuranDensity Z).symm
    _ ≤ (homTuranNumber Z t : ℝ) / (t.choose k : ℝ) :=
        homTuranDensity_le_homTuranNumber_div_choose Z hkt
    _ ≤ alpha hk1 + ε := (div_le_iff₀ hchoose_pos).mpr hnum_le

/-- **Part II (lower bound for every zycle)**: for every integer $k \ge 3$ and every $\ell \ge 2$,
$\alpha^{(k)} \le \pi(Z^{(k)}_\ell)$. -/
theorem alpha_le_singleTuranDensity_zycle {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ) :
    alpha (by omega : 1 ≤ k) ≤ singleTuranDensity (zycle (by omega : 1 ≤ k) hℓ) := by
  have hk1 : 1 ≤ k := by omega
  rw [alpha_def]
  refine ciSup_le fun n ↦ ?_
  have hhom_le : homTuranDensity (ladder hk1 (n + 1)) ≤
      singleTuranDensity (zycle hk1 hℓ) := by
    rw [homTuranDensity_def, singleTuranDensity_def]
    refine turanDensity_le_of_forall_isFree fun hH ↦ ?_
    rw [isFree_homQuotientFamily_iff_isHomFree] at hH
    rw [isFree_singletonFamily_iff]
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases ladder_isHom_zycle (by omega : 2 ≤ k) hℓ with ⟨σ, hσ⟩
    exact isHomFree_iff.mp hH (f ∘ σ) ((isEmbed_iff.mp hf).2.comp hσ)
  calc singleTuranDensity (ladder hk1 (n + 1))
      = homTuranDensity (ladder hk1 (n + 1)) :=
        (homTuranDensity_eq_singleTuranDensity _).symm
    _ ≤ singleTuranDensity (zycle hk1 hℓ) := hhom_le

/-- **Part II (Turán density of the family of all $k$-uniform zycles)**: for every integer
$k \ge 3$, $\pi(\mathcal{Z}^{(k)}) = \alpha^{(k)}$. -/
theorem turanDensity_zycleFamily_eq_alpha {k : ℕ} (hk : 3 ≤ k) :
    turanDensity k (zycleFamily (by omega : 1 ≤ k)) = alpha (by omega : 1 ≤ k) := by
  have hk1 : 1 ≤ k := by omega
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases singleTuranDensity_zycle_le_alpha_add hk hε with ⟨M, hM, hM_le⟩
    have hfam_le : turanDensity k (zycleFamily hk1) ≤ singleTuranDensity (zycle hk1 hM) := by
      rw [singleTuranDensity_def]
      refine turanDensity_mono_family ?_
      intro G hG
      rw [zycleFamily_def]
      exact ⟨M, hM, hG⟩
    exact hfam_le.trans hM_le
  · rw [alpha_def]
    refine ciSup_le fun n ↦ ?_
    have hhom_le : homTuranDensity (ladder hk1 (n + 1)) ≤ turanDensity k (zycleFamily hk1) := by
      rw [homTuranDensity_def]
      refine turanDensity_le_of_forall_isFree fun hH ↦ ?_
      rw [isFree_homQuotientFamily_iff_isHomFree] at hH
      rw [isFree_iff]
      rintro F hZ hemb
      rw [zycleFamily_def] at hZ
      rcases hZ with ⟨ℓ, hℓ, hZ_mem⟩
      rw [singletonFamily_def] at hZ_mem
      rcases isIso_iff.mp hZ_mem.2 with ⟨ι⟩
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      rcases ladder_isHom_zycle (by omega : 2 ≤ k) hℓ with ⟨σ, hσ⟩
      exact isHomFree_iff.mp hH (f ∘ ι ∘ σ)
        ((isEmbed_iff.mp hf).2.comp ((isEmbed_iff.mp ι.isInducedEmbed.isEmbed).2.comp hσ))
    calc singleTuranDensity (ladder hk1 (n + 1))
        = homTuranDensity (ladder hk1 (n + 1)) :=
          (homTuranDensity_eq_singleTuranDensity _).symm
      _ ≤ turanDensity k (zycleFamily hk1) := hhom_le

end ZycleBounds

end Papers.arxiv_2405_08239
