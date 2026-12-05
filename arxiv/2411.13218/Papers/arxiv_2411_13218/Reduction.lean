module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Papers.arxiv_2411_13218.Tree
import Papers.arxiv_2411_13218.Minimal
import Papers.arxiv_2411_13218.Restrict

/-!
# CAD Reductions, Refinement Order, Algorithm `Minimal`, and Confluence

This module formalizes Section 4.3–4.4 of *On Minimal and Minimum Cylindrical Algebraic
Decompositions* (`arXiv:2411.13218`, `main.tex:608–724`):

## Main definitions

* `Papers.arxiv_2411_13218.minimalAlgo`: **Algorithm `\ref{algo:Min}`** (`Minimal(𝒞, S)`),
  computing a minimal CAD adapted to `S` below `𝒞` by terminating reductions.

## Main results

* `Papers.arxiv_2411_13218.exists_cadRed_between`: single-step reduction existence for `𝒞' < 𝒞`.
* `Papers.arxiv_2411_13218.reflTransGen_cadRed_iff_le`: **Theorem `\ref{prop:lien-red-ordre}`**,
  `𝒞 →* 𝒞' ↔ 𝒞' ≤ 𝒞`.
* `Papers.arxiv_2411_13218.isMinimalCAD_iff_normal`: minimal CADs are normal forms of `CADRed S`.
* `Papers.arxiv_2411_13218.minimalAlgo_le`, `minimalAlgo_isMinimal`: correctness of
  **Algorithm `\ref{algo:Min}`**.
* `Papers.arxiv_2411_13218.confluent_cadRed_iff_locallyConfluent`: **Lemma (`main.tex:711`)**,
  global confluence iff local confluence (via Newman's Lemma from
  `Cslib.Foundations.Relation.Confluence`).
* `Papers.arxiv_2411_13218.exists_minimumCAD_iff_confluent`: **Theorem (`main.tex:717`)**,
  `CAD(S)` has a minimum iff `CADRed S` is confluent.
-/

open Set Function

public section

namespace Papers.arxiv_2411_13218

/-! ### Semialgebraicity of half-cylinders bounded by a stack section -/

private theorem isSemialgebraic_biUnion_finset {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a ∈ s, TauCeti.IsSemialgebraic (f a)) :
    TauCeti.IsSemialgebraic (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have heq : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem isSemialgebraic_snocStackCell {m u : ℕ} {B : Set (Fin m → ℝ)}
    {θ : Fin u → B → ℝ} (hθ : IsSnocSemialgebraicStack B θ) (idx : Fin (2 * u + 1)) :
    TauCeti.IsSemialgebraic (snocStackCell B θ idx) := by
  by_cases hev : idx.val % 2 = 0
  · rw [snocStackCell_of_even B θ idx hev]
    exact hθ.isSemialgebraic_sector _
  · rw [snocStackCell_of_odd B θ idx hev]
    exact hθ.isSemialgebraic_section _

private theorem isSemialgebraic_snocSector_single_of_stack {m u : ℕ} {B : Set (Fin m → ℝ)}
    {θ : Fin u → B → ℝ} (hθ : IsSnocSemialgebraicStack B θ) (l : Fin u) :
    TauCeti.IsSemialgebraic (snocSector B (fun _ : Fin 1 ↦ θ l) 0) ∧
    TauCeti.IsSemialgebraic (snocSector B (fun _ : Fin 1 ↦ θ l) 1) := by
  classical
  have hcov : ∀ y : Fin (m + 1) → ℝ, Fin.init y ∈ B →
      ∃ idx : Fin (2 * u + 1), y ∈ snocStackCell B θ idx := by
    intro y hyB
    have hmem : y ∈ ⋃₀ snocStackCells B θ := by
      rw [sUnion_snocStackCells (fun x ↦ (hθ.strictMono x).monotone)]
      exact hyB
    obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 hmem
    rw [← range_snocStackCell] at hE
    obtain ⟨idx, rfl⟩ := hE
    exact ⟨idx, hyE⟩
  constructor
  · have heq : snocSector B (fun _ : Fin 1 ↦ θ l) 0 =
        ⋃ idx ∈ Finset.univ.filter (fun idx : Fin (2 * u + 1) ↦ idx.val < 2 * l.val + 1),
          snocStackCell B θ idx := by
      ext y
      simp only [mem_snocSector, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyB, -, hlt⟩
        have hlt_l : y (Fin.last m) < θ l ⟨Fin.init y, hyB⟩ := hlt 0 le_rfl
        obtain ⟨idx, hyidx⟩ := hcov y hyB
        refine ⟨idx, ?_, hyidx⟩
        by_contra hge
        have hge' : 2 * l.val + 1 ≤ idx.val := not_lt.1 hge
        by_cases hev : idx.val % 2 = 0
        · rw [snocStackCell_of_even B θ idx hev, mem_snocSector] at hyidx
          obtain ⟨_, h1, _⟩ := hyidx
          have h := h1 l (by rw [Fin.lt_def]; simp; omega)
          exact lt_asymm hlt_l h
        · rw [snocStackCell_of_odd B θ idx hev, mem_snocSection] at hyidx
          obtain ⟨_, hval⟩ := hyidx
          have hle : l ≤ (⟨idx.val / 2, by omega⟩ : Fin u) := by
            rw [Fin.le_def]; change l.val ≤ idx.val / 2; omega
          have h := (hθ.strictMono ⟨Fin.init y, hyB⟩).monotone hle
          rw [hval] at h
          exact not_lt_of_ge h hlt_l
      · rintro ⟨idx, hidx_lt, hyidx⟩
        by_cases hev : idx.val % 2 = 0
        · rw [snocStackCell_of_even B θ idx hev, mem_snocSector] at hyidx
          obtain ⟨hyB, _, h2⟩ := hyidx
          refine ⟨hyB, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ ?_⟩
          exact h2 l (by rw [Fin.le_def]; simp; omega)
        · rw [snocStackCell_of_odd B θ idx hev, mem_snocSection] at hyidx
          obtain ⟨hyB, hval⟩ := hyidx
          refine ⟨hyB, fun i hi ↦ absurd hi (by rw [Fin.lt_def]; simp), fun i _ ↦ ?_⟩
          have hlt' : (⟨idx.val / 2, by omega⟩ : Fin u) < l := by
            rw [Fin.lt_def]; change idx.val / 2 < l.val; omega
          rw [← hval]
          exact hθ.strictMono ⟨Fin.init y, hyB⟩ hlt'
    rw [heq]
    exact isSemialgebraic_biUnion_finset _ _ fun idx _ ↦ isSemialgebraic_snocStackCell hθ idx
  · have heq : snocSector B (fun _ : Fin 1 ↦ θ l) 1 =
        ⋃ idx ∈ Finset.univ.filter (fun idx : Fin (2 * u + 1) ↦ 2 * l.val + 1 < idx.val),
          snocStackCell B θ idx := by
      ext y
      simp only [mem_snocSector, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyB, hgt, -⟩
        have hgt_l : θ l ⟨Fin.init y, hyB⟩ < y (Fin.last m) := hgt 0 (by decide)
        obtain ⟨idx, hyidx⟩ := hcov y hyB
        refine ⟨idx, ?_, hyidx⟩
        by_contra hle
        have hle' : idx.val ≤ 2 * l.val + 1 := not_lt.1 hle
        by_cases hev : idx.val % 2 = 0
        · rw [snocStackCell_of_even B θ idx hev, mem_snocSector] at hyidx
          obtain ⟨_, _, h2⟩ := hyidx
          have h := h2 l (by rw [Fin.le_def]; simp; omega)
          exact lt_asymm hgt_l h
        · rw [snocStackCell_of_odd B θ idx hev, mem_snocSection] at hyidx
          obtain ⟨_, hval⟩ := hyidx
          have hle_u : (⟨idx.val / 2, by omega⟩ : Fin u) ≤ l := by
            rw [Fin.le_def]; change idx.val / 2 ≤ l.val; omega
          have h := (hθ.strictMono ⟨Fin.init y, hyB⟩).monotone hle_u
          rw [hval] at h
          exact not_lt_of_ge h hgt_l
      · rintro ⟨idx, hidx_gt, hyidx⟩
        by_cases hev : idx.val % 2 = 0
        · rw [snocStackCell_of_even B θ idx hev, mem_snocSector] at hyidx
          obtain ⟨hyB, h1, _⟩ := hyidx
          refine ⟨hyB, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
          · exact h1 l (by rw [Fin.lt_def]; simp; omega)
          · exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi
        · rw [snocStackCell_of_odd B θ idx hev, mem_snocSection] at hyidx
          obtain ⟨hyB, hval⟩ := hyidx
          refine ⟨hyB, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
          · have hlt' : l < (⟨idx.val / 2, by omega⟩ : Fin u) := by
              rw [Fin.lt_def]; change l.val < idx.val / 2; omega
            rw [← hval]
            exact hθ.strictMono ⟨Fin.init y, hyB⟩ hlt'
          · exfalso; have hi0 : i = 0 := Fin.eq_zero i; subst hi0; rw [Fin.le_def] at hi; simp at hi
    rw [heq]
    exact isSemialgebraic_biUnion_finset _ _ fun idx _ ↦ isSemialgebraic_snocStackCell hθ idx

/-! ### Single-step reduction existence for `𝒞' < 𝒞` -/

/-- Key step of Theorem `\ref{prop:lien-red-ordre}` (`main.tex:615–632`): whenever `𝒞' < 𝒞` in
`AdaptedCAD S`, there exists an intermediate `𝒟 ∈ CAD(S)` with `𝒟 → 𝒞'` in one CAD reduction step
and `𝒟 ≤ 𝒞`. -/
theorem exists_cadRed_between {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S}
    (hlt : 𝒞' < 𝒞) :
    ∃ 𝒟 : AdaptedCAD S, CADRed S 𝒟 𝒞' ∧ 𝒟 ≤ 𝒞 := by
  classical
  have hle : 𝒞'.toCAD ≤ 𝒞.toCAD := hlt.le
  have hne : 𝒞'.toCAD ≠ 𝒞.toCAD := fun h ↦ hlt.ne (AdaptedCAD.ext h)
  -- Pick the least level `p ≤ n` where `𝒞'.level p ≠ 𝒞.level p`.
  have hex_diff : ∃ k : ℕ, ∃ hk : k ≤ n, 𝒞'.toCAD.level k hk ≠ 𝒞.toCAD.level k hk :=
    ⟨n, le_rfl, by simpa [CAD.level_self] using hne⟩
  obtain ⟨p, hp_le, hp_ne, hp_min⟩ :
      ∃ p : ℕ, ∃ hp : p ≤ n, 𝒞'.toCAD.level p hp ≠ 𝒞.toCAD.level p hp ∧
        ∀ m < p, ∀ hm : m ≤ n, 𝒞'.toCAD.level m hm = 𝒞.toCAD.level m hm := by
    refine ⟨Nat.find hex_diff, (Nat.find_spec hex_diff).1, (Nat.find_spec hex_diff).2,
      fun m hm hmle ↦ ?_⟩
    by_contra hneq
    exact Nat.find_min hex_diff hm ⟨hmle, hneq⟩
  have hp_pos : 0 < p := by
    by_contra h0
    obtain rfl : p = 0 := by omega
    apply hp_ne
    ext E
    rw [CAD.level_zero_cells, CAD.level_zero_cells]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hq_eq : 𝒞'.toCAD.level q (by omega) = 𝒞.toCAD.level q (by omega) :=
    hp_min q (by omega) (by omega)
  set 𝒞'₁ : CAD (q + 1) := 𝒞'.toCAD.level (q + 1) hp_le
  set 𝒞₁ : CAD (q + 1) := 𝒞.toCAD.level (q + 1) hp_le
  have hle₁ : 𝒞'₁ ≤ 𝒞₁ := CAD.level_mono hle (q + 1) hp_le
  have hproj_eq : 𝒞'₁.project = 𝒞₁.project := by
    rw [CAD.project_level_succ 𝒞'.toCAD q hp_le, CAD.project_level_succ 𝒞.toCAD q hp_le, hq_eq]
  -- Find a base cell `B` and a section `l` of `𝒞₁` over `B` not in `𝒞'₁`.
  have hex_sec : ∃ B ∈ 𝒞'₁.project.cells, ∃ l : Fin (𝒞₁.stackCount B),
      ∀ r : Fin (𝒞'₁.stackCount B),
        snocSection B (𝒞₁.stackFun B) l ≠ snocSection B (𝒞'₁.stackFun B) r := by
    by_contra hno
    push Not at hno
    apply hp_ne
    ext E
    have hstack_eq : ∀ B ∈ 𝒞'₁.project.cells,
        snocStackCells B (𝒞'₁.stackFun B) = snocStackCells B (𝒞₁.stackFun B) := by
      intro B hB
      have hB₁ : B ∈ 𝒞₁.project.cells := hproj_eq ▸ hB
      obtain ⟨x₀, hx₀⟩ := 𝒞'₁.project.isCAD.nonempty_of_mem hB
      have hrev : ∀ r : Fin (𝒞'₁.stackCount B), ∃ l : Fin (𝒞₁.stackCount B),
          snocSection B (𝒞'₁.stackFun B) r = snocSection B (𝒞₁.stackFun B) l := by
        intro r
        have hmem' : snocSection B (𝒞'₁.stackFun B) r ∈ 𝒞'₁.cells := by
          have := 𝒞'₁.stackCell_mem hB ⟨2 * r.val + 1, by omega⟩
          rwa [CAD.stackCell_eq_snocStackCell, snocStackCell_odd] at this
        obtain ⟨ℱ, hℱsub, hEq⟩ := (CAD.le_iff_exists_sUnion.1 hle₁) _ hmem'
        have hx_in : Fin.snoc x₀ (𝒞'₁.stackFun B r ⟨x₀, hx₀⟩) ∈ ⋃₀ ℱ := by
          rw [← hEq, mem_snocSection]
          exact ⟨by simpa using hx₀, by simp⟩
        obtain ⟨F, hFℱ, hxF⟩ := mem_sUnion.1 hx_in
        have hF_mem : F ∈ 𝒞₁.cells := hℱsub hFℱ
        have hF_sub : F ⊆ snocSection B (𝒞'₁.stackFun B) r := hEq ▸ subset_sUnion_of_mem hFℱ
        have hF_init : Fin.init '' F = B := by
          have hFp : Fin.init '' F ∈ 𝒞₁.project.cells := by
            rw [CAD.project_cells]; exact mem_image_of_mem _ hF_mem
          exact 𝒞₁.project.isCAD.isPartition.pairwiseDisjoint.elim hFp hB₁
            (not_disjoint_iff.2 ⟨x₀, ⟨_, hxF, by simp⟩, hx₀⟩)
        have hF_st : F ∈ snocStackCells B (𝒞₁.stackFun B) := by
          rw [← 𝒞₁.cells_over_eq_snocStackCells hB₁]; exact ⟨hF_mem, hF_init⟩
        rcases mem_snocStackCells.1 hF_st with ⟨l, rfl⟩ | ⟨j, rfl⟩
        · refine ⟨l, ?_⟩
          ext y
          simp only [mem_snocSection]
          refine exists_congr fun hyB ↦ ?_
          have hyF : Fin.snoc (Fin.init y) (𝒞₁.stackFun B l ⟨Fin.init y, hyB⟩) ∈
              snocSection B (𝒞₁.stackFun B) l := by
            rw [mem_snocSection]; exact ⟨by simpa using hyB, by simp⟩
          have hy' := mem_snocSection.1 (hF_sub hyF)
          simp only [Fin.init_snoc, Fin.snoc_last] at hy'
          rw [hy'.2]
        · exfalso
          have hinf := fiber_snocSector_infinite
            (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono j hx₀
          have hsub_fib : fiber (snocSector B (𝒞₁.stackFun B) j) x₀ ⊆
              fiber (snocSection B (𝒞'₁.stackFun B) r) x₀ :=
            fun t ht ↦ mem_fiber.2 (hF_sub (mem_fiber.1 ht))
          rw [fiber_snocSection _ r hx₀] at hsub_fib
          exact hinf ((finite_singleton _).subset hsub_fib)
      have hrange : range (fun r ↦ 𝒞'₁.stackFun B r ⟨x₀, hx₀⟩) =
          range (fun l ↦ 𝒞₁.stackFun B l ⟨x₀, hx₀⟩) := by
        ext t
        simp only [mem_range]
        constructor
        · rintro ⟨r, rfl⟩
          obtain ⟨l, hl⟩ := hrev r
          refine ⟨l, ?_⟩
          have hx : Fin.snoc x₀ (𝒞₁.stackFun B l ⟨x₀, hx₀⟩) ∈ snocSection B (𝒞'₁.stackFun B) r := by
            rw [hl, mem_snocSection]; exact ⟨by simpa using hx₀, by simp⟩
          simpa using (mem_snocSection.1 hx).2.symm
        · rintro ⟨l, rfl⟩
          obtain ⟨r, hr⟩ := hno B hB l
          refine ⟨r, ?_⟩
          have hx : Fin.snoc x₀ (𝒞₁.stackFun B l ⟨x₀, hx₀⟩) ∈ snocSection B (𝒞'₁.stackFun B) r := by
            rw [← hr, mem_snocSection]; exact ⟨by simpa using hx₀, by simp⟩
          simpa using (mem_snocSection.1 hx).2
      have hcard : 𝒞'₁.stackCount B = 𝒞₁.stackCount B := by
        have h1 := Set.ncard_range_of_injective
          ((𝒞'₁.isSnocSemialgebraicStack_stackFun hB).strictMono ⟨x₀, hx₀⟩).injective
        have h2 := Set.ncard_range_of_injective
          ((𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono ⟨x₀, hx₀⟩).injective
        rw [hrange] at h1
        have := h1.symm.trans h2
        simpa [Nat.card_eq_fintype_card] using this
      have hfun : ∀ (r : Fin (𝒞'₁.stackCount B)) (x : B),
          𝒞'₁.stackFun B r x = 𝒞₁.stackFun B (r.cast hcard) x := by
        intro r x
        have h1 : ∀ (i : Fin (𝒞'₁.stackCount B)),
            𝒞'₁.stackFun B i ⟨x₀, hx₀⟩ = 𝒞₁.stackFun B (i.cast hcard) ⟨x₀, hx₀⟩ := by
          have hs1 : StrictMono (fun i : Fin (𝒞'₁.stackCount B) ↦
              𝒞'₁.stackFun B i ⟨x₀, hx₀⟩) :=
            (𝒞'₁.isSnocSemialgebraicStack_stackFun hB).strictMono ⟨x₀, hx₀⟩
          have hs2 : StrictMono (fun i : Fin (𝒞'₁.stackCount B) ↦
              𝒞₁.stackFun B (i.cast hcard) ⟨x₀, hx₀⟩) := fun a b hab ↦
            (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono ⟨x₀, hx₀⟩
              (by rw [Fin.lt_def] at hab ⊢; simpa using hab)
          have hr2 : range (fun i : Fin (𝒞'₁.stackCount B) ↦ 𝒞'₁.stackFun B i ⟨x₀, hx₀⟩) =
              range (fun i : Fin (𝒞'₁.stackCount B) ↦
                𝒞₁.stackFun B (i.cast hcard) ⟨x₀, hx₀⟩) := by
            rw [hrange]
            ext t; simp only [mem_range]
            exact ⟨fun ⟨l, hl⟩ ↦ ⟨l.cast hcard.symm, by simpa using hl⟩,
              fun ⟨i, hi⟩ ↦ ⟨i.cast hcard, hi⟩⟩
          exact fun i ↦ congrFun ((hs1.range_inj_of_wellFoundedLT hs2).1 hr2) i
        obtain ⟨l, hl⟩ := hrev r
        have hxl : 𝒞'₁.stackFun B r ⟨x₀, hx₀⟩ = 𝒞₁.stackFun B l ⟨x₀, hx₀⟩ := by
          have hx : Fin.snoc x₀ (𝒞₁.stackFun B l ⟨x₀, hx₀⟩) ∈ snocSection B (𝒞'₁.stackFun B) r := by
            rw [hl, mem_snocSection]; exact ⟨by simpa using hx₀, by simp⟩
          simpa using (mem_snocSection.1 hx).2
        have hl_eq : l = r.cast hcard :=
          ((𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono ⟨x₀, hx₀⟩).injective
            (hxl.symm.trans (h1 r))
        subst hl_eq
        have hx : Fin.snoc x.1 (𝒞₁.stackFun B (r.cast hcard) x) ∈
            snocSection B (𝒞'₁.stackFun B) r := by
          rw [hl, mem_snocSection]; exact ⟨by simp, by simp⟩
        simpa using (mem_snocSection.1 hx).2
      rw [← range_snocStackCell, ← range_snocStackCell]
      ext F
      simp only [mem_range]
      constructor
      · rintro ⟨idx, rfl⟩
        exact ⟨idx.cast (by omega), (snocStackCell_eq_of_stackFun_eq hcard hfun idx).symm⟩
      · rintro ⟨idx, rfl⟩
        refine ⟨idx.cast (by omega), ?_⟩
        have h := snocStackCell_eq_of_stackFun_eq hcard hfun (idx.cast (by omega))
        have hc :
            ((idx.cast (show 2 * 𝒞₁.stackCount B + 1 = 2 * 𝒞'₁.stackCount B + 1 by omega)).cast
              (by omega)) = idx := Fin.ext rfl
        rwa [hc] at h
    constructor
    · intro hE
      have hB : Fin.init '' E ∈ 𝒞'₁.project.cells := by
        rw [CAD.project_cells]; exact mem_image_of_mem _ hE
      have hB₁ : Fin.init '' E ∈ 𝒞₁.project.cells := hproj_eq ▸ hB
      have hst : E ∈ snocStackCells (Fin.init '' E) (𝒞'₁.stackFun (Fin.init '' E)) := by
        rw [← 𝒞'₁.cells_over_eq_snocStackCells hB]; exact ⟨hE, rfl⟩
      rw [hstack_eq _ hB, ← 𝒞₁.cells_over_eq_snocStackCells hB₁] at hst
      exact hst.1
    · intro hE
      have hB₁ : Fin.init '' E ∈ 𝒞₁.project.cells := by
        rw [CAD.project_cells]; exact mem_image_of_mem _ hE
      have hB : Fin.init '' E ∈ 𝒞'₁.project.cells := hproj_eq.symm ▸ hB₁
      have hst : E ∈ snocStackCells (Fin.init '' E) (𝒞₁.stackFun (Fin.init '' E)) := by
        rw [← 𝒞₁.cells_over_eq_snocStackCells hB₁]; exact ⟨hE, rfl⟩
      rw [← hstack_eq _ hB, ← 𝒞'₁.cells_over_eq_snocStackCells hB] at hst
      exact hst.1
  obtain ⟨B, hB, l, hl_ne⟩ := hex_sec
  have hB₁ : B ∈ 𝒞₁.project.cells := hproj_eq ▸ hB
  set u' : ℕ := 𝒞'₁.stackCount B
  set θ' : Fin u' → B → ℝ := 𝒞'₁.stackFun B
  set θ : Fin (𝒞₁.stackCount B) → B → ℝ := 𝒞₁.stackFun B
  set g : B → ℝ := θ l
  -- `snocSection B θ l` lies in a cell `E'` of `𝒞'₁` over `B`, which must be a sector `j₀`.
  have hsec_mem : snocSection B θ l ∈ 𝒞₁.cells := by
    have := 𝒞₁.stackCell_mem hB₁ ⟨2 * l.val + 1, by omega⟩
    rwa [CAD.stackCell_eq_snocStackCell, snocStackCell_odd] at this
  obtain ⟨E', hE'_mem, hsec_sub⟩ := CAD.le_iff_forall_exists_subset.1 hle₁ _ hsec_mem
  have hE'_init : Fin.init '' E' = B := by
    have hEp : Fin.init '' E' ∈ 𝒞'₁.project.cells := by
      rw [CAD.project_cells]; exact mem_image_of_mem _ hE'_mem
    obtain ⟨x₀, hx₀⟩ := 𝒞'₁.project.isCAD.nonempty_of_mem hB
    have hxsec : Fin.snoc x₀ (g ⟨x₀, hx₀⟩) ∈ snocSection B θ l := by
      rw [mem_snocSection]; exact ⟨by simpa using hx₀, by simp [g]⟩
    exact 𝒞'₁.project.isCAD.isPartition.pairwiseDisjoint.elim hEp hB
      (not_disjoint_iff.2 ⟨x₀, ⟨_, hsec_sub hxsec, by simp⟩, hx₀⟩)
  have hE'_st : E' ∈ snocStackCells B θ' := by
    rw [← 𝒞'₁.cells_over_eq_snocStackCells hB]; exact ⟨hE'_mem, hE'_init⟩
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (u' + 1), E' = snocSector B θ' j₀ := by
    rcases mem_snocStackCells.1 hE'_st with ⟨r, rfl⟩ | ⟨j₀, rfl⟩
    · exfalso
      apply hl_ne r
      ext y
      simp only [mem_snocSection]
      refine exists_congr fun hyB ↦ ?_
      have hy : Fin.snoc (Fin.init y) (g ⟨Fin.init y, hyB⟩) ∈ snocSection B θ' r :=
        hsec_sub (by rw [mem_snocSection]; exact ⟨by simpa using hyB, by simp [g]⟩)
      have := (mem_snocSection.1 hy).2
      simp only [Fin.init_snoc, Fin.snoc_last] at this
      rw [this]
    · exact ⟨j₀, rfl⟩
  have hlo : ∀ (r : Fin u') (x : B), r.castSucc < j₀ → θ' r x < g x := by
    intro r x hr
    have hx : Fin.snoc x.1 (g x) ∈ snocSector B θ' j₀ :=
      hsec_sub (by rw [mem_snocSection]; exact ⟨by simp, by simp [g]⟩)
    obtain ⟨_, h1, _⟩ := mem_snocSector.1 hx
    simpa [g] using h1 r hr
  have hhi : ∀ (r : Fin u') (x : B), j₀ ≤ r.castSucc → g x < θ' r x := by
    intro r x hr
    have hx : Fin.snoc x.1 (g x) ∈ snocSector B θ' j₀ :=
      hsec_sub (by rw [mem_snocSection]; exact ⟨by simp, by simp [g]⟩)
    obtain ⟨_, _, h2⟩ := mem_snocSector.1 hx
    simpa [g] using h2 r hr
  -- Build the inserted stack `θ_ins` over `B` and the level-`q+1` CAD `𝒟p`.
  let θ_ins : Fin (u' + 1) → B → ℝ := insertFun θ' j₀ g
  have hθ_ins : IsSnocSemialgebraicStack B θ_ins := by
    have hg_sec : TauCeti.IsSemialgebraic (snocSection B (fun _ : Fin 1 ↦ g) 0) := by
      have heq : snocSection B (fun _ : Fin 1 ↦ g) 0 = snocSection B θ l := by
        ext y; simp [mem_snocSection, g]
      rw [heq]
      exact (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).isSemialgebraic_section l
    obtain ⟨hg_below, hg_above⟩ :=
      isSemialgebraic_snocSector_single_of_stack (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁) l
    exact isSnocSemialgebraicStack_insertFun (𝒞'₁.isSnocSemialgebraicStack_stackFun hB) j₀
      ((𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).continuous l) hg_sec hg_below hg_above hlo hhi
  let k𝒟 : Set (Fin q → ℝ) → ℕ := fun C ↦ if C = B then u' + 1 else 𝒞'₁.stackCount C
  let θ𝒟 : ∀ C : Set (Fin q → ℝ), Fin (k𝒟 C) → C → ℝ := fun C ↦
    if hCB : C = B then
      fun i x ↦ θ_ins (i.cast (by simp [k𝒟, hCB])) ⟨x.1, hCB ▸ x.2⟩
    else
      fun i x ↦ 𝒞'₁.stackFun C (i.cast (by simp [k𝒟, hCB])) x
  have hθ𝒟 : ∀ C ∈ 𝒞'₁.project.cells, IsSnocSemialgebraicStack C (θ𝒟 C) := by
    intro C hC
    by_cases hCB : C = B
    · subst hCB
      have heq : θ𝒟 C = fun i ↦ θ_ins (i.cast (by simp [k𝒟])) := by
        funext i x; simp [θ𝒟]
      rw [heq]
      exact hθ_ins.cast (by simp [k𝒟])
    · have heq : θ𝒟 C = fun i ↦ 𝒞'₁.stackFun C (i.cast (by simp [k𝒟, hCB])) := by
        funext i x; simp [θ𝒟, hCB]
      rw [heq]
      exact (𝒞'₁.isSnocSemialgebraicStack_stackFun hC).cast (by simp [k𝒟, hCB])
  let 𝒟p : CAD (q + 1) := CAD.ofStacks 𝒞'₁.project k𝒟 θ𝒟 hθ𝒟
  have h𝒟p_proj : 𝒟p.project = 𝒞'₁.project := CAD.project_ofStacks 𝒞'₁.project k𝒟 θ𝒟 hθ𝒟
  have h𝒟p_over_B : {E ∈ 𝒟p.cells | Fin.init '' E = B} = snocStackCells B θ_ins := by
    ext E
    simp only [mem_ofPred_eq, 𝒟p, CAD.ofStacks_cells, mem_iUnion₂]
    constructor
    · rintro ⟨⟨C, hC, hE⟩, hinit⟩
      have hEC := image_init_of_mem_snocStackCells (hθ𝒟 C hC).strictMono hE
      rw [hEC] at hinit
      subst hinit
      have heq : θ𝒟 C = fun i ↦ θ_ins (i.cast (by simp [k𝒟])) := by
        funext i x; simp [θ𝒟]
      rw [heq, snocStackCells_cast (show u' + 1 = k𝒟 C by simp [k𝒟])] at hE
      exact hE
    · intro hE
      have heq : θ𝒟 B = fun i ↦ θ_ins (i.cast (by simp [k𝒟])) := by
        funext i x; simp [θ𝒟]
      have hEB : E ∈ snocStackCells B (θ𝒟 B) := by
        rw [heq, snocStackCells_cast (show u' + 1 = k𝒟 B by simp [k𝒟])]; exact hE
      exact ⟨⟨B, hB, hEB⟩, image_init_of_mem_snocStackCells (hθ𝒟 B hB).strictMono hEB⟩
  have h𝒟p_over_ne : ∀ C ∈ 𝒞'₁.project.cells, C ≠ B →
      {E ∈ 𝒟p.cells | Fin.init '' E = C} = snocStackCells C (𝒞'₁.stackFun C) := by
    intro C hC hCB
    ext E
    simp only [mem_ofPred_eq, 𝒟p, CAD.ofStacks_cells, mem_iUnion₂]
    constructor
    · rintro ⟨⟨C', hC', hE⟩, hinit⟩
      have hEC := image_init_of_mem_snocStackCells (hθ𝒟 C' hC').strictMono hE
      rw [hEC] at hinit
      subst hinit
      have heq : θ𝒟 C' = fun i ↦ 𝒞'₁.stackFun C' (i.cast (by simp [k𝒟, hCB])) := by
        funext i x; simp [θ𝒟, hCB]
      rw [heq, snocStackCells_cast (show 𝒞'₁.stackCount C' = k𝒟 C' by simp [k𝒟, hCB])] at hE
      exact hE
    · intro hE
      have heq : θ𝒟 C = fun i ↦ 𝒞'₁.stackFun C (i.cast (by simp [k𝒟, hCB])) := by
        funext i x; simp [θ𝒟, hCB]
      have hEC : E ∈ snocStackCells C (θ𝒟 C) := by
        rw [heq, snocStackCells_cast (show 𝒞'₁.stackCount C = k𝒟 C by simp [k𝒟, hCB])]; exact hE
      exact ⟨⟨C, hC, hEC⟩, image_init_of_mem_snocStackCells (hθ𝒟 C hC).strictMono hEC⟩
  -- Prove `𝒞'₁ ≤ 𝒟p`.
  have h𝒞'₁_le_𝒟p : 𝒞'₁ ≤ 𝒟p := by
    rw [CAD.le_iff_forall_exists_subset]
    intro E hE
    have hC : Fin.init '' E ∈ 𝒞'₁.project.cells := by
      rw [← h𝒟p_proj, CAD.project_cells]; exact mem_image_of_mem _ hE
    by_cases hCB : Fin.init '' E = B
    · have hEst : E ∈ snocStackCells B θ_ins := by
        rw [← h𝒟p_over_B]; exact ⟨hE, hCB⟩
      rw [← range_snocStackCell] at hEst
      obtain ⟨idx, rfl⟩ := hEst
      obtain ⟨hlow, hhigh, hmid⟩ := snocStackCell_insertFun_eq hθ_ins.strictMono
      by_cases h1 : idx.val < 2 * j₀.val
      · refine ⟨snocStackCell B θ' ⟨idx.val, by omega⟩, ?_, ?_⟩
        · rw [← CAD.stackCell_eq_snocStackCell]; exact 𝒞'₁.stackCell_mem hB _
        · have heq := hlow ⟨idx.val, by omega⟩ h1
          have hcast : (⟨idx.val, by omega⟩ : Fin (2 * (u' + 1) + 1)) = idx := Fin.ext rfl
          rw [hcast] at heq
          exact heq.subset
      · by_cases h2 : 2 * j₀.val + 2 < idx.val
        · refine ⟨snocStackCell B θ' ⟨idx.val - 2, by omega⟩, ?_, ?_⟩
          · rw [← CAD.stackCell_eq_snocStackCell]; exact 𝒞'₁.stackCell_mem hB _
          · have heq := hhigh ⟨idx.val - 2, by omega⟩ (by dsimp only; omega)
            have hcast : (⟨idx.val - 2 + 2, by omega⟩ : Fin (2 * (u' + 1) + 1)) = idx :=
              Fin.ext (by dsimp only; omega)
            rw [hcast] at heq
            exact heq.subset
        · refine ⟨snocStackCell B θ' ⟨2 * j₀.val, by omega⟩, ?_, ?_⟩
          · rw [← CAD.stackCell_eq_snocStackCell]; exact 𝒞'₁.stackCell_mem hB _
          · rw [← hmid]
            have hcases : idx.val = 2 * j₀.val ∨ idx.val = 2 * j₀.val + 1 ∨
                idx.val = 2 * j₀.val + 2 := by omega
            rcases hcases with he | he | he
            · have : idx = ⟨2 * j₀.val, by omega⟩ := Fin.ext he
              rw [this]; exact subset_union_left.trans subset_union_left
            · have : idx = ⟨2 * j₀.val + 1, by omega⟩ := Fin.ext he
              rw [this]; exact subset_union_right.trans subset_union_left
            · have : idx = ⟨2 * j₀.val + 2, by omega⟩ := Fin.ext he
              rw [this]; exact subset_union_right
    · have hEst : E ∈ snocStackCells (Fin.init '' E) (𝒞'₁.stackFun (Fin.init '' E)) := by
        rw [← h𝒟p_over_ne _ hC hCB]; exact ⟨hE, rfl⟩
      rw [← 𝒞'₁.cells_over_eq_snocStackCells hC] at hEst
      exact ⟨E, hEst.1, Subset.rfl⟩
  -- Prove `𝒟p ≤ 𝒞₁`.
  have h𝒟p_le_𝒞₁ : 𝒟p ≤ 𝒞₁ := by
    rw [CAD.le_iff_forall_exists_subset]
    intro F hF
    have hC₁ : Fin.init '' F ∈ 𝒞₁.project.cells := by
      rw [CAD.project_cells]; exact mem_image_of_mem _ hF
    have hC : Fin.init '' F ∈ 𝒞'₁.project.cells := hproj_eq.symm ▸ hC₁
    obtain ⟨E', hE'mem, hFE'⟩ := CAD.le_iff_forall_exists_subset.1 hle₁ F hF
    have hE'init : Fin.init '' E' = Fin.init '' F := by
      have hEp : Fin.init '' E' ∈ 𝒞'₁.project.cells := by
        rw [CAD.project_cells]; exact mem_image_of_mem _ hE'mem
      obtain ⟨x, hxF⟩ := 𝒞₁.isCAD.nonempty_of_mem hF
      exact 𝒞'₁.project.isCAD.isPartition.pairwiseDisjoint.elim hEp hC
        (not_disjoint_iff.2 ⟨Fin.init x, mem_image_of_mem _ (hFE' hxF), mem_image_of_mem _ hxF⟩)
    by_cases hCB : Fin.init '' F = B
    · have hE'st : E' ∈ snocStackCells B θ' := by
        rw [← 𝒞'₁.cells_over_eq_snocStackCells hB]; exact ⟨hE'mem, hE'init.trans hCB⟩
      by_cases hEq : E' = snocSector B θ' j₀
      · subst hEq
        have hFst : F ∈ snocStackCells B θ := by
          rw [← 𝒞₁.cells_over_eq_snocStackCells hB₁]; exact ⟨hF, hCB⟩
        have hmem_𝒟p : ∀ E ∈ snocStackCells B θ_ins, E ∈ 𝒟p.cells := fun E hE ↦
          (h𝒟p_over_B.symm ▸ hE).1
        have hsub_lo : ∀ y ∈ snocSector B θ' j₀,
            (hyB : Fin.init y ∈ B) → y (Fin.last q) < g ⟨Fin.init y, hyB⟩ →
            y ∈ snocSector B θ_ins j₀.castSucc := by
          intro y hy hyB hlt_g
          obtain ⟨_, h1, h2⟩ := mem_snocSector.1 hy
          refine mem_snocSector.2 ⟨hyB, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · have hi' : i < j₀ := Fin.castSucc_lt_castSucc_iff.1 hi
            rw [show θ_ins i = θ' ⟨i.val, by omega⟩ from insertFun_of_lt _ _ _ hi']
            exact h1 ⟨i.val, by omega⟩ (by rw [Fin.lt_def] at hi' ⊢; simpa using hi')
          · by_cases hij : i = j₀
            · subst hij
              simpa [θ_ins, insertFun_self] using hlt_g
            · have hgt : j₀ < i := lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hi) (Ne.symm hij)
              rw [show θ_ins i = θ' ⟨i.val - 1, by omega⟩ from insertFun_of_gt _ _ _ hgt]
              exact h2 ⟨i.val - 1, by omega⟩ (by
                rw [Fin.le_def]; rw [Fin.lt_def] at hgt; change j₀.val ≤ i.val - 1; omega)
        have hsub_hi : ∀ y ∈ snocSector B θ' j₀,
            (hyB : Fin.init y ∈ B) → g ⟨Fin.init y, hyB⟩ < y (Fin.last q) →
            y ∈ snocSector B θ_ins j₀.succ := by
          intro y hy hyB hgt_g
          obtain ⟨_, h1, h2⟩ := mem_snocSector.1 hy
          refine mem_snocSector.2 ⟨hyB, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · by_cases hij : i = j₀
            · subst hij
              simpa [θ_ins, insertFun_self] using hgt_g
            · have hlt_i : i < j₀ := by
                rw [Fin.lt_def] at hi ⊢; simp at hi
                have : i.val ≠ j₀.val := fun h ↦ hij (Fin.ext h)
                omega
              rw [show θ_ins i = θ' ⟨i.val, by omega⟩ from insertFun_of_lt _ _ _ hlt_i]
              exact h1 ⟨i.val, by omega⟩ (by rw [Fin.lt_def] at hlt_i ⊢; simpa using hlt_i)
          · have hgt : j₀ < i := by
              rw [Fin.le_def] at hi; rw [Fin.lt_def]; simp at hi; omega
            rw [show θ_ins i = θ' ⟨i.val - 1, by omega⟩ from insertFun_of_gt _ _ _ hgt]
            exact h2 ⟨i.val - 1, by omega⟩ (by
              rw [Fin.le_def]; rw [Fin.lt_def] at hgt; change j₀.val ≤ i.val - 1; omega)
        rcases mem_snocStackCells.1 hFst with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rcases lt_trichotomy m l with hml | rfl | hlm
          · refine ⟨snocSector B θ_ins j₀.castSucc,
              hmem_𝒟p _ (snocSector_mem_snocStackCells θ_ins _), fun y hy ↦ ?_⟩
            obtain ⟨hyB, hval⟩ := mem_snocSection.1 hy
            exact hsub_lo y (hFE' hy) hyB
              (hval.symm ▸ (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono _ hml)
          · refine ⟨snocSection B θ_ins j₀,
              hmem_𝒟p _ (snocSection_mem_snocStackCells θ_ins _), fun y hy ↦ ?_⟩
            obtain ⟨hyB, hval⟩ := mem_snocSection.1 hy
            exact mem_snocSection.2 ⟨hyB, by simpa [θ_ins, insertFun_self, g] using hval⟩
          · refine ⟨snocSector B θ_ins j₀.succ,
              hmem_𝒟p _ (snocSector_mem_snocStackCells θ_ins _), fun y hy ↦ ?_⟩
            obtain ⟨hyB, hval⟩ := mem_snocSection.1 hy
            exact hsub_hi y (hFE' hy) hyB
              (hval.symm ▸ (𝒞₁.isSnocSemialgebraicStack_stackFun hB₁).strictMono _ hlm)
        · by_cases hml : m ≤ l.castSucc
          · refine ⟨snocSector B θ_ins j₀.castSucc,
              hmem_𝒟p _ (snocSector_mem_snocStackCells θ_ins _), fun y hy ↦ ?_⟩
            obtain ⟨hyB, _, h2⟩ := mem_snocSector.1 hy
            exact hsub_lo y (hFE' hy) hyB (h2 l hml)
          · have hlm : l.castSucc < m := not_le.1 hml
            refine ⟨snocSector B θ_ins j₀.succ,
              hmem_𝒟p _ (snocSector_mem_snocStackCells θ_ins _), fun y hy ↦ ?_⟩
            obtain ⟨hyB, h1, _⟩ := mem_snocSector.1 hy
            exact hsub_hi y (hFE' hy) hyB (h1 l hlm)
      · rw [← range_snocStackCell] at hE'st
        obtain ⟨idx, rfl⟩ := hE'st
        obtain ⟨hlow, hhigh, -⟩ := snocStackCell_insertFun_eq hθ_ins.strictMono
        have hidx_ne : idx.val ≠ 2 * j₀.val := by
          intro h; apply hEq
          have : idx = ⟨2 * j₀.val, by omega⟩ := Fin.ext h
          rw [this, snocStackCell_even]
        have hE'_𝒟p : snocStackCell B θ' idx ∈ 𝒟p.cells := by
          have hst : snocStackCell B θ' idx ∈ snocStackCells B θ_ins := by
            by_cases hlt : idx.val < 2 * j₀.val
            · rw [← hlow idx hlt]; exact snocStackCell_mem B θ_ins _
            · rw [← hhigh idx (by omega)]; exact snocStackCell_mem B θ_ins _
          exact (h𝒟p_over_B.symm ▸ hst).1
        exact ⟨snocStackCell B θ' idx, hE'_𝒟p, hFE'⟩
    · have hE'st : E' ∈ snocStackCells (Fin.init '' F) (𝒞'₁.stackFun (Fin.init '' F)) := by
        rw [← 𝒞'₁.cells_over_eq_snocStackCells hC]; exact ⟨hE'mem, hE'init⟩
      have hE'𝒟p : E' ∈ 𝒟p.cells := ((h𝒟p_over_ne _ hC hCB).symm ▸ hE'st).1
      exact ⟨E', hE'𝒟p, hFE'⟩
  -- Lift `𝒟p` from level `q + 1` to level `n` via `liftRestrict`.
  let 𝒟 : AdaptedCAD S :=
    ⟨liftRestrict 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p,
      𝒞'.adapted.of_le (le_liftRestrict 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p)⟩
  have h𝒟_le_𝒞 : 𝒟 ≤ 𝒞 := liftRestrict_le hp_le h𝒞'₁_le_𝒟p hle h𝒟p_le_𝒞₁
  -- Verify `CADRedRule 𝒟 (J ++ [2 * j₀.val + 2]) 𝒞'`.
  have hB_q : B ∈ (𝒞'.toCAD.level q (by omega)).cells := by
    rwa [← CAD.project_level_succ 𝒞'.toCAD q hp_le]
  obtain ⟨J, hJ, -⟩ := (𝒞'.toCAD.level q (by omega)).existsUnique_cellAt hB_q
  let a : ℕ := 2 * j₀.val + 2
  let A : List ℕ := J ++ [a]
  have hlev : ∀ (k : ℕ) (hk : k ≤ q),
      𝒟.toCAD.level k (by omega) = 𝒞'.toCAD.level k (by omega) := by
    intro k hk
    change (liftRestrict 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p).level k (by omega) = _
    rw [level_liftRestrict_of_le 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p (by omega)]
    rw [CAD.level_project 𝒟p k hk, h𝒟p_proj, CAD.project_level_succ 𝒞'.toCAD q hp_le,
      CAD.level_level 𝒞'.toCAD (by omega) hk]
  have hlev_p : 𝒟.toCAD.level (q + 1) hp_le = 𝒟p := by
    change (liftRestrict 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p).level (q + 1) hp_le = 𝒟p
    simpa [CAD.level_self] using level_liftRestrict_of_le 𝒞'.toCAD hp_le 𝒟p h𝒞'₁_le_𝒟p le_rfl
  obtain ⟨hcntB, hfunB⟩ := 𝒟p.stackFun_unique (h𝒟p_proj.symm ▸ hB) hθ_ins.strictMono h𝒟p_over_B
  have hcellB : ∀ idx : Fin (2 * 𝒟p.stackCount B + 1),
      𝒟p.stackCell B idx = snocStackCell B θ_ins (idx.cast (by omega)) := fun idx ↦ by
    rw [CAD.stackCell_eq_snocStackCell]
    exact snocStackCell_eq_of_stackFun_eq hcntB hfunB idx
  have h𝒟p_ne_stack : ∀ C ∈ 𝒞'₁.project.cells, C ≠ B →
      ∃ hcnt : 𝒟p.stackCount C = 𝒞'₁.stackCount C,
        ∀ idx : Fin (2 * 𝒟p.stackCount C + 1),
          𝒟p.stackCell C idx = 𝒞'₁.stackCell C (idx.cast (by omega)) := by
    intro C hC hCB
    obtain ⟨hcnt, hfn⟩ := 𝒟p.stackFun_unique (h𝒟p_proj.symm ▸ hC)
      (𝒞'₁.isSnocSemialgebraicStack_stackFun hC).strictMono (h𝒟p_over_ne C hC hCB)
    refine ⟨hcnt, fun idx ↦ ?_⟩
    rw [CAD.stackCell_eq_snocStackCell, CAD.stackCell_eq_snocStackCell]
    exact snocStackCell_eq_of_stackFun_eq hcnt hfn idx
  have hoff : ∀ C ∈ (𝒞'.toCAD.level q (by omega)).cells, C ≠ B →
      𝒟.subtreeFrom (k := q) (d := n - q) (by omega) C =
        𝒞'.subtreeFrom (k := q) (d := n - q) (by omega) C ∧
      ∀ rest, 𝒟.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest =
        𝒞'.toCAD.cellFrom (k := q) (d := n - q) (by omega) C rest := by
    intro C hC hCB
    have hCproj : C ∈ 𝒞'₁.project.cells := by
      rwa [CAD.project_level_succ 𝒞'.toCAD q hp_le]
    obtain ⟨hcntC, hcellC⟩ := h𝒟p_ne_stack C hCproj hCB
    have hdn : n - q = (n - (q + 1)) + 1 := by omega
    have hsub_eq : ∀ j : Fin (2 * 𝒟p.stackCount C + 1),
        𝒟.subtreeFrom (k := q + 1) (d := n - (q + 1)) (by omega) (𝒟p.stackCell C j) =
          𝒞'.subtreeFrom (k := q + 1) (d := n - (q + 1)) (by omega)
            (𝒞'₁.stackCell C (j.cast (by omega))) ∧
        ∀ r', 𝒟.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega) (𝒟p.stackCell C j) r' =
          𝒞'.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega)
            (𝒞'₁.stackCell C (j.cast (by omega))) r' := by
      intro j
      have hEj : 𝒟p.stackCell C j = 𝒞'₁.stackCell C (j.cast (by omega)) := hcellC j
      have hDj_mem : 𝒟p.stackCell C j ∈ (𝒟.toCAD.level (q + 1) hp_le).cells := by
        rw [hlev_p]; exact 𝒟p.stackCell_mem (h𝒟p_proj.symm ▸ hCproj) j
      have hFj_mem : 𝒞'₁.stackCell C (j.cast (by omega)) ∈ 𝒞'₁.cells :=
        𝒞'₁.stackCell_mem hCproj (j.cast (by omega))
      obtain ⟨ht, hc⟩ := liftRestrict_subtreeFrom_and_cellFrom 𝒞' hp_le 𝒟p h𝒞'₁_le_𝒟p
        (k := q + 1) (d := n - (q + 1)) (by omega) le_rfl hDj_mem hFj_mem hEj.subset
      refine ⟨ht, fun r' ↦ ?_⟩
      rw [hc r']
      cases hopt : 𝒞'.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega)
          (𝒞'₁.stackCell C (j.cast (by omega))) r' with
      | none => rfl
      | some E' =>
        simp only [Option.map_some, Option.some.injEq]
        have hE'proj := (𝒞'.toCAD.cellFrom_spec (by omega) hFj_mem hopt).2
        ext x
        simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hEj ▸ hE'proj ▸ mem_image_of_mem _ hx⟩⟩
    have hmain : ∀ (d₁ : ℕ) (hd₁ : q + d₁ = n) (hdeq : d₁ = (n - (q + 1)) + 1),
        𝒟.subtreeFrom hd₁ C = 𝒞'.subtreeFrom hd₁ C ∧
        ∀ rest, 𝒟.toCAD.cellFrom hd₁ C rest = 𝒞'.toCAD.cellFrom hd₁ C rest := by
      rintro _ hd₁ rfl
      have hcntC_lev : (𝒟.toCAD.level (q + 1) hp_le).stackCount C =
          (𝒞'.toCAD.level (q + 1) hp_le).stackCount C := by
        rw [hlev_p]; exact hcntC
      constructor
      · rw [AdaptedCAD.subtreeFrom_succ, AdaptedCAD.subtreeFrom_succ]
        refine CADTree.node_eq_of_eq hcntC_lev fun j ↦ ?_
        rw [CAD.stackCell_eq_of_eq hlev_p C j.val j.isLt]
        exact (hsub_eq ⟨j.val, by rw [← hlev_p]; exact j.isLt⟩).1
      · intro rest
        cases rest with
        | nil => rw [CAD.cellFrom_succ_nil, CAD.cellFrom_succ_nil]
        | cons i r' =>
          rw [CAD.cellFrom_succ_cons, CAD.cellFrom_succ_cons]
          split_ifs with h1 h2 h2
          · rw [CAD.stackCell_eq_of_eq hlev_p C (i - 1) (by omega)]
            exact (hsub_eq ⟨i - 1, by rw [← hlev_p]; omega⟩).2 r'
          · omega
          · omega
          · rfl
    exact hmain (n - q) (by omega) hdn
  obtain ⟨hlow, hhigh, hmid⟩ := snocStackCell_insertFun_eq hθ_ins.strictMono
  let mapIdx : Fin (2 * 𝒟p.stackCount B + 1) → Fin (2 * u' + 1) := fun idx ↦
    if h1 : idx.val < 2 * j₀.val then ⟨idx.val, by omega⟩
    else if idx.val ≤ 2 * j₀.val + 2 then ⟨2 * j₀.val, by omega⟩
    else ⟨idx.val - 2, by have := idx.isLt; omega⟩
  have hB_idx_sub : ∀ idx : Fin (2 * 𝒟p.stackCount B + 1),
      𝒟p.stackCell B idx ⊆ 𝒞'₁.stackCell B (mapIdx idx) := by
    intro idx
    dsimp only [mapIdx]
    rw [hcellB idx, CAD.stackCell_eq_snocStackCell]
    split_ifs with h1 h2
    · have := hlow ⟨idx.val, by omega⟩ h1
      have hcast : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin (2 * (u' + 1) + 1)) =
          idx.cast (by omega) := Fin.ext rfl
      rw [hcast] at this
      exact this.subset
    · rw [← hmid]
      have hcases : idx.val = 2 * j₀.val ∨ idx.val = 2 * j₀.val + 1 ∨
          idx.val = 2 * j₀.val + 2 := by omega
      rcases hcases with he | he | he
      · have : idx.cast (by omega) = (⟨2 * j₀.val, by omega⟩ : Fin (2 * (u' + 1) + 1)) :=
          Fin.ext he
        rw [this]; exact subset_union_left.trans subset_union_left
      · have : idx.cast (by omega) = (⟨2 * j₀.val + 1, by omega⟩ : Fin (2 * (u' + 1) + 1)) :=
          Fin.ext he
        rw [this]; exact subset_union_right.trans subset_union_left
      · have : idx.cast (by omega) = (⟨2 * j₀.val + 2, by omega⟩ : Fin (2 * (u' + 1) + 1)) :=
          Fin.ext he
        rw [this]; exact subset_union_right
    · have := hhigh ⟨idx.val - 2, by have := idx.isLt; omega⟩ (by dsimp only; omega)
      have hcast : (⟨idx.val - 2 + 2, by have := idx.isLt; omega⟩ : Fin (2 * (u' + 1) + 1)) =
          idx.cast (by omega) := Fin.ext (by simp only [Fin.val_cast]; omega)
      rw [hcast] at this
      exact this.subset
  have hB_child_eq : ∀ idx : Fin (2 * 𝒟p.stackCount B + 1),
      𝒟.subtreeFrom (k := q + 1) (d := n - (q + 1)) (by omega) (𝒟p.stackCell B idx) =
        𝒞'.subtreeFrom (k := q + 1) (d := n - (q + 1)) (by omega) (𝒞'₁.stackCell B (mapIdx idx)) ∧
      ∀ r' E𝒟,
        𝒟.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega) (𝒟p.stackCell B idx) r' =
          some E𝒟 →
        ∃ E', 𝒞'.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega)
            (𝒞'₁.stackCell B (mapIdx idx)) r' = some E' ∧ E𝒟 ⊆ E' := by
    intro idx
    have hDj : 𝒟p.stackCell B idx ∈ (𝒟.toCAD.level (q + 1) hp_le).cells := by
      rw [hlev_p]; exact 𝒟p.stackCell_mem (h𝒟p_proj.symm ▸ hB) idx
    have hFj : 𝒞'₁.stackCell B (mapIdx idx) ∈ 𝒞'₁.cells := 𝒞'₁.stackCell_mem hB (mapIdx idx)
    obtain ⟨ht, hc⟩ := liftRestrict_subtreeFrom_and_cellFrom 𝒞' hp_le 𝒟p h𝒞'₁_le_𝒟p
      (k := q + 1) (d := n - (q + 1)) (by omega) le_rfl hDj hFj (hB_idx_sub idx)
    refine ⟨ht, fun r' E𝒟 hE𝒟 ↦ ?_⟩
    rw [hc r'] at hE𝒟
    cases hopt : 𝒞'.toCAD.cellFrom (k := q + 1) (d := n - (q + 1)) (by omega)
        (𝒞'₁.stackCell B (mapIdx idx)) r' with
    | none => simp [hopt] at hE𝒟
    | some E' =>
      simp only [hopt, Option.map_some, Option.some.injEq] at hE𝒟
      exact ⟨E', rfl, hE𝒟 ▸ inter_subset_left⟩
  have hB_all :
      IsTreeRedRule (𝒟.subtreeFrom (k := q) (d := n - q) (by omega) B) [a] ∧
      (𝒟.subtreeFrom (k := q) (d := n - q) (by omega) B).reduce [a] =
        𝒞'.subtreeFrom (k := q) (d := n - q) (by omega) B ∧
      ∀ rest E𝒟,
        𝒟.toCAD.cellFrom (k := q) (d := n - q) (by omega) B rest = some E𝒟 →
        ∃ E', 𝒞'.toCAD.cellFrom (k := q) (d := n - q) (by omega) B (psiMap [a] rest) = some E' ∧
          E𝒟 ⊆ E' := by
    have hdn : n - q = (n - (q + 1)) + 1 := by omega
    have hmain : ∀ (d₁ : ℕ) (hd₁ : q + d₁ = n) (hdeq : d₁ = (n - (q + 1)) + 1),
        IsTreeRedRule (𝒟.subtreeFrom hd₁ B) [a] ∧
        (𝒟.subtreeFrom hd₁ B).reduce [a] = 𝒞'.subtreeFrom hd₁ B ∧
        ∀ rest E𝒟, 𝒟.toCAD.cellFrom hd₁ B rest = some E𝒟 →
          ∃ E', 𝒞'.toCAD.cellFrom hd₁ B (psiMap [a] rest) = some E' ∧ E𝒟 ⊆ E' := by
      rintro _ hd₁ rfl
      have hcntB_lev : (𝒟.toCAD.level (q + 1) hp_le).stackCount B = 𝒟p.stackCount B := by
        rw [hlev_p]
      have ha_cond :
          2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * (𝒟.toCAD.level (q + 1) hp_le).stackCount B + 1 := by
        rw [hcntB_lev]; dsimp only [a]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [AdaptedCAD.subtreeFrom_succ, isTreeRedRule_singleton_iff]
        refine ⟨ha_cond, ?_, ?_⟩
        · rw [CAD.stackCell_eq_of_eq hlev_p B (a - 2) (by omega),
            CAD.stackCell_eq_of_eq hlev_p B (a - 1) (by omega)]
          have h1 := (hB_child_eq ⟨a - 2, by rw [← hcntB_lev]; omega⟩).1
          have h2 := (hB_child_eq ⟨a - 1, by rw [← hcntB_lev]; omega⟩).1
          have hi1 : ¬ (a - 2 < 2 * j₀.val) ∧ a - 2 ≤ 2 * j₀.val + 2 := by dsimp only [a]; omega
          have hi2 : ¬ (a - 1 < 2 * j₀.val) ∧ a - 1 ≤ 2 * j₀.val + 2 := by dsimp only [a]; omega
          simp only [mapIdx, hi1.1, hi1.2, ↓reduceDIte, ↓reduceIte] at h1
          simp only [mapIdx, hi2.1, hi2.2, ↓reduceDIte, ↓reduceIte] at h2
          exact h1.trans h2.symm
        · rw [CAD.stackCell_eq_of_eq hlev_p B (a - 1) (by omega),
            CAD.stackCell_eq_of_eq hlev_p B a (by omega)]
          have h2 := (hB_child_eq ⟨a - 1, by rw [← hcntB_lev]; omega⟩).1
          have h3 := (hB_child_eq ⟨a, by rw [← hcntB_lev]; omega⟩).1
          have hi2 : ¬ (a - 1 < 2 * j₀.val) ∧ a - 1 ≤ 2 * j₀.val + 2 := by dsimp only [a]; omega
          have hi3 : ¬ (a < 2 * j₀.val) ∧ a ≤ 2 * j₀.val + 2 := by dsimp only [a]; omega
          simp only [mapIdx, hi2.1, hi2.2, ↓reduceDIte, ↓reduceIte] at h2
          simp only [mapIdx, hi3.1, hi3.2, ↓reduceDIte, ↓reduceIte] at h3
          exact h2.trans h3.symm
      · rw [AdaptedCAD.subtreeFrom_succ, AdaptedCAD.subtreeFrom_succ,
          CADTree.reduce_singleton _ ha_cond]
        refine CADTree.node_eq_of_eq (by rw [hcntB_lev, hcntB]; change u' + 1 - 1 = u'; omega)
          fun j ↦ ?_
        split_ifs with hj
        · rw [CAD.stackCell_eq_of_eq hlev_p B j.val (by omega)]
          have h1 := (hB_child_eq ⟨j.val, by rw [← hcntB_lev]; omega⟩).1
          by_cases hlt : j.val < 2 * j₀.val
          · simp only [mapIdx, hlt, ↓reduceDIte] at h1
            exact h1
          · have hmid_j : j.val = 2 * j₀.val := by dsimp only [a] at hj; omega
            have hle_j : j.val ≤ 2 * j₀.val + 2 := by omega
            simp only [mapIdx, hlt, hle_j, ↓reduceDIte, ↓reduceIte] at h1
            rw [h1]
            congr 2; exact Fin.ext hmid_j.symm
        · rw [CAD.stackCell_eq_of_eq hlev_p B (j.val + 2) (by omega)]
          have h2 := (hB_child_eq ⟨j.val + 2, by rw [← hcntB_lev]; omega⟩).1
          have h1' : ¬ (j.val + 2 < 2 * j₀.val) := by dsimp only [a] at hj; omega
          have h2' : ¬ (j.val + 2 ≤ 2 * j₀.val + 2) := by dsimp only [a] at hj; omega
          simp only [mapIdx, h1', h2', ↓reduceDIte, ↓reduceIte] at h2
          rw [h2]
          congr 2
      · intro rest E𝒟 hE𝒟
        cases rest with
        | nil => rw [CAD.cellFrom_succ_nil] at hE𝒟; cases hE𝒟
        | cons i r' =>
          rw [CAD.cellFrom_succ_cons] at hE𝒟
          split_ifs at hE𝒟 with hi
          rw [CAD.stackCell_eq_of_eq hlev_p B (i - 1) (by omega)] at hE𝒟
          have hsub := (hB_child_eq ⟨i - 1, by rw [← hcntB_lev]; omega⟩).2 r' E𝒟 hE𝒟
          rw [psiMap_singleton_cons]
          split_ifs with heq hgt
          · have hi' : 1 ≤ i - 1 ∧
                i - 1 ≤ 2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1 := by
              change 1 ≤ i - 1 ∧ i - 1 ≤ 2 * u' + 1; dsimp only [a] at heq; omega
            rw [CAD.cellFrom_succ_cons]
            simp only [hi', and_self, ↓reduceDIte]
            have h1 : ¬ (i - 1 < 2 * j₀.val) ∧ i - 1 ≤ 2 * j₀.val + 2 := by
              dsimp only [a] at heq; omega
            simp only [mapIdx, h1.1, h1.2, ↓reduceDIte, ↓reduceIte] at hsub
            have hidx : (⟨i - 1 - 1, by omega⟩ :
                Fin (2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1)) =
                ⟨2 * j₀.val, by omega⟩ :=
              Fin.ext (by dsimp only [a] at heq; dsimp only; omega)
            rwa [hidx]
          · have hi' : 1 ≤ i - 2 ∧
                i - 2 ≤ 2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1 := by
              change 1 ≤ i - 2 ∧ i - 2 ≤ 2 * u' + 1; dsimp only [a] at hgt; omega
            rw [CAD.cellFrom_succ_cons]
            simp only [hi', and_self, ↓reduceDIte]
            by_cases h1 : i = a + 1
            · have hc : ¬ (i - 1 < 2 * j₀.val) ∧ i - 1 ≤ 2 * j₀.val + 2 := by
                dsimp only [a] at h1; omega
              simp only [mapIdx, hc.1, hc.2, ↓reduceDIte, ↓reduceIte] at hsub
              have hidx : (⟨i - 2 - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1)) =
                  ⟨2 * j₀.val, by omega⟩ :=
                Fin.ext (by dsimp only [a] at h1; dsimp only; omega)
              rwa [hidx]
            · have hc1 : ¬ (i - 1 < 2 * j₀.val) := by dsimp only [a] at hgt; omega
              have hc2 : ¬ (i - 1 ≤ 2 * j₀.val + 2) := by dsimp only [a] at hgt h1; omega
              simp only [mapIdx, hc1, hc2, ↓reduceDIte, ↓reduceIte] at hsub
              have hidx : (⟨i - 2 - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1)) =
                  ⟨i - 1 - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rwa [hidx]
          · have hi' : 1 ≤ i ∧
                i ≤ 2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1 := by
              change 1 ≤ i ∧ i ≤ 2 * u' + 1; dsimp only [a] at heq hgt; omega
            rw [CAD.cellFrom_succ_cons]
            simp only [hi', and_self, ↓reduceDIte]
            by_cases h1 : i = a - 1
            · have hc : ¬ (i - 1 < 2 * j₀.val) ∧ i - 1 ≤ 2 * j₀.val + 2 := by
                dsimp only [a] at h1; omega
              simp only [mapIdx, hc.1, hc.2, ↓reduceDIte, ↓reduceIte] at hsub
              have hidx : (⟨i - 1, by omega⟩ :
                  Fin (2 * (𝒞'.toCAD.level (q + 1) hp_le).stackCount B + 1)) =
                  ⟨2 * j₀.val, by omega⟩ :=
                Fin.ext (by dsimp only [a] at h1; dsimp only; omega)
              rwa [hidx]
            · have hc : i - 1 < 2 * j₀.val := by dsimp only [a] at heq hgt h1; omega
              simp only [mapIdx, hc, ↓reduceDIte] at hsub
              exact hsub
    exact hmain (n - q) (by omega) hdn
  have huniv : (univ : Set (Fin 0 → ℝ)) ∈ (𝒞'.toCAD.level 0 (Nat.zero_le n)).cells := by
    rw [CAD.level_zero_cells]; exact mem_singleton _
  obtain ⟨hrule_top, hred_top, hsub_top⟩ := onPath_rule_of_level_eq (by omega) a hlev hoff
    hB_all.1 hB_all.2.1 hB_all.2.2 (Nat.zero_add q) huniv (by rwa [← CAD.cellAt_eq_cellFrom])
  have hrule_tree : IsTreeRedRule 𝒟.tree A := by
    rw [AdaptedCAD.tree_eq_subtreeFrom]; exact hrule_top
  have hred_tree : 𝒟.tree.reduce A = 𝒞'.tree := by
    rw [AdaptedCAD.tree_eq_subtreeFrom, AdaptedCAD.tree_eq_subtreeFrom]; exact hred_top
  refine ⟨𝒟, cadRed_iff.2 ⟨A, cadRedRule_iff.2 ⟨hrule_tree, ?_⟩⟩, h𝒟_le_𝒞⟩
  ext E'
  rw [mem_mergedCellsOfRule, hred_tree]
  constructor
  · intro hE'
    obtain ⟨I', hI', -⟩ := 𝒞'.toCAD.existsUnique_cellAt hE'
    have hI'_leaf : I' ∈ 𝒞'.tree.leaves := (𝒞'.mem_tree_leaves_iff I').2 (by simp [hI'])
    refine ⟨I', hI'_leaf, Subset.antisymm ?_ ?_⟩
    · intro x hxE'
      obtain ⟨E𝒟, ⟨hE𝒟, hxE𝒟⟩, -⟩ := 𝒟.toCAD.isCAD.isPartition.2 x
      obtain ⟨I, hI, -⟩ := 𝒟.toCAD.existsUnique_cellAt hE𝒟
      have hI_leaf : I ∈ 𝒟.tree.leaves := (𝒟.mem_tree_leaves_iff I).2 (by simp [hI])
      obtain ⟨E'', hE'', hsub⟩ := hsub_top I E𝒟 (by rwa [← CAD.cellAt_eq_cellFrom])
      rw [← CAD.cellAt_eq_cellFrom] at hE''
      have hE''_mem : E'' ∈ 𝒞'.toCAD.cells := 𝒞'.toCAD.cellAt_mem hE''
      have hEq : E'' = E' := 𝒞'.toCAD.isCAD.isPartition.pairwiseDisjoint.elim hE''_mem hE'
        (not_disjoint_iff.2 ⟨x, hsub hxE𝒟, hxE'⟩)
      have hpsi : psiMap A I = I' := 𝒞'.toCAD.cellAt_inj (hEq ▸ hE'') hI'
      exact mem_sUnion.2 ⟨E𝒟, ⟨I, hI_leaf, hpsi, hI⟩, hxE𝒟⟩
    · refine sUnion_subset ?_
      rintro E𝒟 ⟨I, -, hpsi, hI⟩
      obtain ⟨E'', hE'', hsub⟩ := hsub_top I E𝒟 (by rwa [← CAD.cellAt_eq_cellFrom])
      rw [← CAD.cellAt_eq_cellFrom, hpsi, hI'] at hE''
      exact Option.some.inj hE'' ▸ hsub
  · rintro ⟨I', hI'_leaf, rfl⟩
    obtain ⟨E', hI'⟩ := Option.isSome_iff_exists.1 ((𝒞'.mem_tree_leaves_iff I').1 hI'_leaf)
    have hE'_mem : E' ∈ 𝒞'.toCAD.cells := 𝒞'.toCAD.cellAt_mem hI'
    have hEq : ⋃₀ {E | ∃ I ∈ 𝒟.tree.leaves, psiMap A I = I' ∧ 𝒟.toCAD.cellAt I = some E} = E' := by
      refine Subset.antisymm ?_ ?_
      · refine sUnion_subset ?_
        rintro E𝒟 ⟨I, -, hpsi, hI⟩
        obtain ⟨E'', hE'', hsub⟩ := hsub_top I E𝒟 (by rwa [← CAD.cellAt_eq_cellFrom])
        rw [← CAD.cellAt_eq_cellFrom, hpsi, hI'] at hE''
        exact Option.some.inj hE'' ▸ hsub
      · intro x hxE'
        obtain ⟨E𝒟, ⟨hE𝒟, hxE𝒟⟩, -⟩ := 𝒟.toCAD.isCAD.isPartition.2 x
        obtain ⟨I, hI, -⟩ := 𝒟.toCAD.existsUnique_cellAt hE𝒟
        have hI_leaf : I ∈ 𝒟.tree.leaves := (𝒟.mem_tree_leaves_iff I).2 (by simp [hI])
        obtain ⟨E'', hE'', hsub⟩ := hsub_top I E𝒟 (by rwa [← CAD.cellAt_eq_cellFrom])
        rw [← CAD.cellAt_eq_cellFrom] at hE''
        have hE''_mem : E'' ∈ 𝒞'.toCAD.cells := 𝒞'.toCAD.cellAt_mem hE''
        have hEq' : E'' = E' := 𝒞'.toCAD.isCAD.isPartition.pairwiseDisjoint.elim hE''_mem hE'_mem
          (not_disjoint_iff.2 ⟨x, hsub hxE𝒟, hxE'⟩)
        have hpsi : psiMap A I = I' := 𝒞'.toCAD.cellAt_inj (hEq' ▸ hE'') hI'
        exact mem_sUnion.2 ⟨E𝒟, ⟨I, hI_leaf, hpsi, hI⟩, hxE𝒟⟩
    rwa [hEq]

/-! ### Theorem `\ref{prop:lien-red-ordre}`, Algorithm `\ref{algo:Min}`, and Confluence -/

/-- **Theorem `\ref{prop:lien-red-ordre}`** (`main.tex:610`): for `𝒞, 𝒞' ∈ CAD(S)`,
`𝒞 →* 𝒞'` (via CAD reductions) if and only if `𝒞' ≤ 𝒞`. -/
theorem reflTransGen_cadRed_iff_le {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} :
    Relation.ReflTransGen (CADRed S) 𝒞 𝒞' ↔ 𝒞' ≤ 𝒞 := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact (CADRed.lt hstep).le.trans ih
  · intro hle
    suffices ∀ m : ℕ, ∀ 𝒞' : AdaptedCAD S,
        𝒞' ≤ 𝒞 → 𝒞.toCAD.cells.ncard - 𝒞'.toCAD.cells.ncard = m →
        Relation.ReflTransGen (CADRed S) 𝒞 𝒞' from
      this (𝒞.toCAD.cells.ncard - 𝒞'.toCAD.cells.ncard) 𝒞' hle rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro 𝒞' hle hm
      by_cases hEq : 𝒞' = 𝒞
      · subst hEq; exact Relation.ReflTransGen.refl
      · have hlt : 𝒞' < 𝒞 := lt_of_le_of_ne hle hEq
        obtain ⟨𝒟, h𝒟𝒞', h𝒟𝒞⟩ := exists_cadRed_between hlt
        have hlt1 : 𝒞'.toCAD.cells.ncard < 𝒟.toCAD.cells.ncard :=
          CAD.ncard_lt_of_lt (CADRed.lt h𝒟𝒞')
        have hle2 : 𝒟.toCAD.cells.ncard ≤ 𝒞.toCAD.cells.ncard := by
          by_cases hDEq : 𝒟 = 𝒞
          · rw [hDEq]
          · exact (CAD.ncard_lt_of_lt (lt_of_le_of_ne h𝒟𝒞 (fun h ↦ hDEq (AdaptedCAD.ext h)))).le
        have hsub_lt : 𝒞.toCAD.cells.ncard - 𝒟.toCAD.cells.ncard < m := by omega
        exact (ih _ hsub_lt 𝒟 h𝒟𝒞 rfl).tail h𝒟𝒞'

/-- Minimal CADs adapted to `S` are precisely the normal forms of the CAD reduction system. -/
theorem isMinimalCAD_iff_normal {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 : AdaptedCAD S} :
    IsMinimalCAD 𝒞 ↔ Relation.Normal (CADRed S) 𝒞 := by
  rw [isMinimalCAD_iff]
  constructor
  · rintro hmin ⟨𝒞', hred⟩
    exact (CADRed.lt hred).ne (hmin 𝒞' (CADRed.lt hred).le)
  · intro hnorm 𝒞' hle
    by_contra hne
    have hrtc : Relation.ReflTransGen (CADRed S) 𝒞 𝒞' := reflTransGen_cadRed_iff_le.2 hle
    rcases hrtc.cases_head with rfl | ⟨𝒟, hstep, -⟩
    · exact hne rfl
    · exact hnorm ⟨𝒟, hstep⟩

/-- **Algorithm `\ref{algo:Min}`** (`Minimal(𝒞, S)`, `main.tex:647`): starting from `𝒞 ∈ CAD(S)`,
repeatedly apply any lifting tree reduction rule `Φ_A : 𝒞 → 𝒞'` until none exists. -/
noncomputable def minimalAlgo {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    AdaptedCAD S :=
  @dite _ (∃ p : List ℕ × AdaptedCAD S, IsTreeRedRule 𝒞.tree p.1 ∧ CADRedRule 𝒞 p.1 p.2)
    (Classical.propDecidable _)
    (fun h ↦ minimalAlgo h.choose.2)
    (fun _ ↦ 𝒞)
termination_by 𝒞.toCAD.cells.ncard
decreasing_by
  exact CAD.ncard_lt_of_lt (CADRedRule.lt h.choose_spec.2)

/-- `minimalAlgo 𝒞` is reached from `𝒞` by a finite sequence of CAD reductions. -/
theorem minimalAlgo_reflTransGen {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    Relation.ReflTransGen (CADRed S) 𝒞 (minimalAlgo 𝒞) := by
  classical
  have h : ∀ m (𝒞 : AdaptedCAD S), 𝒞.toCAD.cells.ncard = m →
      Relation.ReflTransGen (CADRed S) 𝒞 (minimalAlgo 𝒞) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro 𝒞 hm
      rw [minimalAlgo]
      split_ifs with hex
      · have hstep : CADRed S 𝒞 hex.choose.2 := cadRed_iff.2 ⟨hex.choose.1, hex.choose_spec.2⟩
        have hlt : hex.choose.2.toCAD.cells.ncard < m :=
          hm ▸ CAD.ncard_lt_of_lt (CADRed.lt hstep)
        exact Relation.ReflTransGen.head hstep (ih _ hlt hex.choose.2 rfl)
      · exact Relation.ReflTransGen.refl
  exact h _ 𝒞 rfl

/-- **Algorithm `\ref{algo:Min}` soundness (refinement)**: `minimalAlgo 𝒞 ≤ 𝒞`. -/
theorem minimalAlgo_le {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    minimalAlgo 𝒞 ≤ 𝒞 :=
  reflTransGen_cadRed_iff_le.1 (minimalAlgo_reflTransGen 𝒞)

/-- **Algorithm `\ref{algo:Min}` soundness (minimality)**: `minimalAlgo 𝒞` is minimal in
`CAD(S)`. -/
theorem minimalAlgo_isMinimal {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    IsMinimalCAD (minimalAlgo 𝒞) := by
  classical
  have h : ∀ m (𝒞 : AdaptedCAD S), 𝒞.toCAD.cells.ncard = m →
      IsMinimalCAD (minimalAlgo 𝒞) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro 𝒞 hm
      rw [minimalAlgo]
      split_ifs with hex
      · have hlt : hex.choose.2.toCAD.cells.ncard < m :=
          hm ▸ CAD.ncard_lt_of_lt (CADRedRule.lt hex.choose_spec.2)
        exact ih _ hlt hex.choose.2 rfl
      · rw [isMinimalCAD_iff_normal]
        rintro ⟨𝒞', hred⟩
        obtain ⟨A, hrule⟩ := cadRed_iff.1 hred
        exact hex ⟨(A, 𝒞'), (cadRedRule_iff.1 hrule).1, hrule⟩
  exact h _ 𝒞 rfl

/-- If `𝒞` is already minimal (no tree reduction rule lifts), `minimalAlgo 𝒞 = 𝒞`. -/
theorem minimalAlgo_eq_self_of_isMinimal {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 : AdaptedCAD S}
    (hmin : IsMinimalCAD 𝒞) : minimalAlgo 𝒞 = 𝒞 :=
  (isMinimalCAD_iff.1 hmin) (minimalAlgo 𝒞) (minimalAlgo_le 𝒞)

/-- **Lemma (`main.tex:711`)**: by termination and Newman's Lemma (`Cslib`), `CAD(S)` is globally
confluent if and only if it is locally confluent. -/
theorem confluent_cadRed_iff_locallyConfluent {n : ℕ} (S : Set (Fin n → ℝ)) :
    Relation.Confluent (CADRed S) ↔ Relation.LocallyConfluent (CADRed S) :=
  ⟨Relation.Confluent.to_locallyConfluent,
    fun h ↦ h.terminating_toConfluent (cadRed_terminating S)⟩

/-- **Theorem (`main.tex:717`)**: for any semialgebraic set `S ⊆ ℝⁿ`, there exists a minimum
element in `CAD(S)` if and only if the CAD reduction system `CADRed S` is confluent. -/
theorem exists_minimumCAD_iff_confluent {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    (∃ ℳ : AdaptedCAD S, IsMinimumCAD ℳ) ↔ Relation.Confluent (CADRed S) := by
  constructor
  · rintro ⟨ℳ, hℳ⟩ _ 𝒞 𝒞' _ _
    exact ⟨ℳ, reflTransGen_cadRed_iff_le.2 (isMinimumCAD_iff.1 hℳ 𝒞),
      reflTransGen_cadRed_iff_le.2 (isMinimumCAD_iff.1 hℳ 𝒞')⟩
  · intro hconf
    rw [← existsUnique_minimalCAD_iff_exists_minimumCAD]
    obtain ⟨𝒞₀⟩ := exists_adaptedCAD hS
    obtain ⟨ℳ, hℳmin, -⟩ := exists_minimalCAD_le 𝒞₀
    refine ⟨ℳ, hℳmin, fun 𝒞 h𝒞min ↦ ?_⟩
    obtain ⟨𝒞top, hℳtop, h𝒞top⟩ := exists_common_refinement ℳ 𝒞
    obtain ⟨𝒟, hℳ𝒟, h𝒞𝒟⟩ := hconf
      (reflTransGen_cadRed_iff_le.2 hℳtop) (reflTransGen_cadRed_iff_le.2 h𝒞top)
    have h1 : 𝒟 = ℳ := (isMinimalCAD_iff.1 hℳmin) 𝒟 (reflTransGen_cadRed_iff_le.1 hℳ𝒟)
    have h2 : 𝒟 = 𝒞 := (isMinimalCAD_iff.1 h𝒞min) 𝒟 (reflTransGen_cadRed_iff_le.1 h𝒞𝒟)
    exact h2.symm.trans h1

end Papers.arxiv_2411_13218
