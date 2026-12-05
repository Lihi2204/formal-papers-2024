module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.EdgeColoring.Distinguishing
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable

/-!
# Affine-Plane BIBD Precoloring and Step 6 Complementation for VD Edge Coloring

Formalization under standard Lean axioms of the affine-plane `(9, 12, 4, 3, 1)`-BIBD construction,
the `2`-regular auxiliary graph `Q` and its vertex-distinguishing pre-edge-coloring `φ₀`, the
`(d + 2)`-regular augmented multigraph `G* = G ⊕ Q`, and Step 6 complementation for the
vertex-distinguishing branch of `\label{thm}` in `arxiv.tex`
(`arXiv:2412.05352v1`).

## Main declarations

- `Papers.«arxiv-2412.05352».affinePlaneBlocks`,
  `Papers.«arxiv-2412.05352».isBIBD_affinePlaneBlocks`,
  `Papers.«arxiv-2412.05352».card_affinePlaneBlocks`,
  `Papers.«arxiv-2412.05352».card_filter_mem_affinePlaneBlocks`: the `12` lines of `AG(2, 3)` on
  `Fin 9` forming an explicit `(9, 3, 1)`-BIBD with point replication `4`.
- `Papers.«arxiv-2412.05352».exists_vd_two_regular_precoloring`: `2`-regular cycle union `Q` and
  vertex-distinguishing `(d + 2)`-edge coloring `φ_Q` for `|V| = 2 * m` (`20 ≤ m ≤ d`).
- `Papers.«arxiv-2412.05352».augmentedMultigraph`,
  `Papers.«arxiv-2412.05352».restrictedEdgeLabeling`,
  `Papers.«arxiv-2412.05352».restrictedEdgeLabeling_incidentColorSet`,
  `Papers.«arxiv-2412.05352».exists_vd_augmented_setup`: loopless `(d + 2)`-regular multigraph
  `G* = G ⊕ Q`, Step 6(i) complementation `s_ψ(v) = [1, d + 2] \ s_{φ₀}(v)`, and VD setup.

## Source correspondence

- `arxiv.tex`, Section 3, Initial Step (lines 441–473;
  `\label{thm-equitable}` is in `SpanningSubgraphSD`) and Step 6 (lines 1047–1050,
  `\label{thm}`(i)).
-/

public section

namespace Papers.arxiv_2412_05352

universe u

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Explicit `(9, 12, 4, 3, 1)`-BIBD on `Fin 9` and Shifted `3`-Blocks -/

private def affinePlaneTriple : Fin 12 → Fin 3 → Fin 9
  | 0 => ![0, 1, 2] | 1 => ![3, 4, 5] | 2 => ![6, 7, 8] | 3 => ![0, 3, 6]
  | 4 => ![1, 4, 7] | 5 => ![2, 5, 8] | 6 => ![0, 4, 8] | 7 => ![1, 5, 6]
  | 8 => ![2, 3, 7] | 9 => ![0, 5, 7] | 10 => ![1, 3, 8] | 11 => ![2, 4, 6]

private def affinePlaneBlock (r : Fin 12) : Finset (Fin 9) :=
  Finset.univ.image (affinePlaneTriple r)

/-- The `12` three-element blocks of the affine plane `AG(2, 3)` on `Fin 9`. -/
def affinePlaneBlocks : Finset (Finset (Fin 9)) := Finset.univ.image affinePlaneBlock

private lemma injective_affinePlaneTriple (r : Fin 12) :
    Function.Injective (affinePlaneTriple r) := by revert r; decide
private lemma injective_affinePlaneBlock : Function.Injective affinePlaneBlock := by decide
private lemma card_affinePlaneBlock (r : Fin 12) : (affinePlaneBlock r).card = 3 := by
  revert r; decide

/-- The affine-plane block family `affinePlaneBlocks` consists of `12` blocks. -/
theorem card_affinePlaneBlocks : affinePlaneBlocks.card = 12 := by decide

private lemma card_filter_pair_affinePlaneBlocks :
    ∀ x y : Fin 9, x ≠ y → (affinePlaneBlocks.filter ({x, y} ⊆ ·)).card = 1 := by decide

/-- The `12` affine-plane blocks `affinePlaneBlocks` form a `(9, 3, 1)`-BIBD on `Fin 9`. -/
theorem isBIBD_affinePlaneBlocks : affinePlaneBlocks.IsBIBD 9 3 1 := by
  rw [Finset.isBIBD_iff]
  refine ⟨Fintype.card_fin 9, Nat.zero_lt_one, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases Finset.mem_image.mp hβ with ⟨r, -, rfl⟩; exact card_affinePlaneBlock r
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    exact card_filter_pair_affinePlaneBlocks x y hxy

/-- Every point of `Fin 9` lies in `4` blocks of `affinePlaneBlocks`. -/
theorem card_filter_mem_affinePlaneBlocks (x : Fin 9) :
    (affinePlaneBlocks.filter (x ∈ ·)).card = 4 := by
  have hmul := isBIBD_affinePlaneBlocks.card_filter_subset_mul_choose_eq
    (S := {x}) (Finset.card_singleton x) (by decide)
  have hsub : affinePlaneBlocks.filter ({x} ⊆ ·) = affinePlaneBlocks.filter (x ∈ ·) := by
    ext β; simp
  rw [hsub] at hmul; norm_num [Nat.choose] at hmul; omega

private lemma card_inter_affinePlaneBlock_le_one {r₁ r₂ : Fin 12} (hne : r₁ ≠ r₂) :
    (affinePlaneBlock r₁ ∩ affinePlaneBlock r₂).card ≤ 1 := by
  by_contra hlt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.not_le.mp hlt)
  have h₁ : affinePlaneBlock r₁ ∈ affinePlaneBlocks.filter (T ⊆ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hTsub.trans Finset.inter_subset_left⟩
  have h₂ : affinePlaneBlock r₂ ∈ affinePlaneBlocks.filter (T ⊆ ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hTsub.trans Finset.inter_subset_right⟩
  have hcard1 := isBIBD_affinePlaneBlocks.card_filter_subset_eq hTcard
  have hle := Finset.one_lt_card.mpr ⟨_, h₁, _, h₂, injective_affinePlaneBlock.ne hne⟩
  omega

private lemma card_filter_mem_affinePlaneBlock (x : Fin 9) :
    (Finset.univ.filter fun r : Fin 12 ↦ x ∈ affinePlaneBlock r).card = 4 := by revert x; decide

private def bibdColor (i : ℕ) (k : Fin 3) : ℕ :=
  9 * (i / 12) + (affinePlaneTriple ⟨i % 12, Nat.mod_lt _ (by decide)⟩ k).1 + 1

private def bibdColorBlock (i : ℕ) : Finset ℕ := Finset.univ.image (bibdColor i)

private lemma bibdColor_injective (i : ℕ) : Function.Injective (bibdColor i) := by
  intro a b h
  let r : Fin 12 := ⟨i % 12, Nat.mod_lt _ (by decide)⟩
  have hval : (affinePlaneTriple r a).1 = (affinePlaneTriple r b).1 := by
    change 9 * (i / 12) + (affinePlaneTriple r a).1 + 1 =
      9 * (i / 12) + (affinePlaneTriple r b).1 + 1 at h
    omega
  exact injective_affinePlaneTriple r (Fin.ext hval)

private lemma bibdColor_pos (i : ℕ) (k : Fin 3) : 1 ≤ bibdColor i k := by
  dsimp only [bibdColor]; omega
private lemma bibdColor_le {i s : ℕ} (hi : i < 12 * s) (k : Fin 3) : bibdColor i k ≤ 9 * s := by
  dsimp only [bibdColor]; have := (affinePlaneTriple ⟨i % 12, Nat.mod_lt _ (by decide)⟩ k).isLt
  omega
private lemma bibdColor_div_eq (i : ℕ) (k : Fin 3) : (bibdColor i k - 1) / 9 = i / 12 := by
  dsimp only [bibdColor]; have := (affinePlaneTriple ⟨i % 12, Nat.mod_lt _ (by decide)⟩ k).isLt
  omega
private lemma bibdColor_mod_mem (i : ℕ) (k : Fin 3) :
    (⟨(bibdColor i k - 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) ∈
      affinePlaneBlock ⟨i % 12, Nat.mod_lt _ (by decide)⟩ := by
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Fin.ext ?_⟩; dsimp only [bibdColor]
  have := (affinePlaneTriple ⟨i % 12, Nat.mod_lt _ (by decide)⟩ k).isLt; omega

private lemma card_inter_bibdColorBlock_le_one {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    (bibdColorBlock i₁ ∩ bibdColorBlock i₂).card ≤ 1 := by
  by_cases hdiv : i₁ / 12 = i₂ / 12
  · have hmod : (⟨i₁ % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12) ≠
        ⟨i₂ % 12, Nat.mod_lt _ (by decide)⟩ := fun heq ↦ by
      have hm : i₁ % 12 = i₂ % 12 := congrArg Fin.val heq; omega
    let f : Fin 9 → ℕ := fun x ↦ 9 * (i₁ / 12) + x.1 + 1
    have hf : Function.Injective f := fun x y h ↦ Fin.ext (by dsimp [f] at h; omega)
    have hblk₁ : bibdColorBlock i₁ =
        (affinePlaneBlock ⟨i₁ % 12, Nat.mod_lt _ (by decide)⟩).image f := by
      ext c; simp [bibdColorBlock, affinePlaneBlock, bibdColor, f]
    have hblk₂ : bibdColorBlock i₂ =
        (affinePlaneBlock ⟨i₂ % 12, Nat.mod_lt _ (by decide)⟩).image f := by
      ext c; simp [bibdColorBlock, affinePlaneBlock, bibdColor, f, hdiv]
    rw [hblk₁, hblk₂, ← Finset.image_inter _ _ hf, Finset.card_image_of_injective _ hf]
    exact card_inter_affinePlaneBlock_le_one hmod
  · rw [show bibdColorBlock i₁ ∩ bibdColorBlock i₂ = ∅ by
      ext c; simp only [bibdColorBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
      have h₁ := bibdColor_div_eq i₁ k₁; have h₂ := bibdColor_div_eq i₂ k₂
      rw [hk₂, h₁] at h₂; exact hdiv h₂]
    exact Nat.zero_le 1

/-! ### 2. The `2`-Regular Cycle Union `Q` and its BIBD Precoloring `φ_Q` -/

private def cycleAdj {r' : ℕ} (u v : Fin r') : Prop :=
  u ≠ v ∧ ((u.1 + 1) % r' = v.1 ∨ (v.1 + 1) % r' = u.1)

private instance instDecidableRelCycleAdj {r' : ℕ} : DecidableRel (@cycleAdj r') :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private def triCycleAdj (t r' : ℕ) :
    (Fin t × Fin 3) ⊕ Fin r' → (Fin t × Fin 3) ⊕ Fin r' → Prop
  | Sum.inl p, Sum.inl q => p.1 = q.1 ∧ p.2 ≠ q.2
  | Sum.inr u, Sum.inr v => cycleAdj u v
  | _, _ => False

private instance instDecidableRelTriCycleAdj (t r' : ℕ) : DecidableRel (triCycleAdj t r')
  | Sum.inl p, Sum.inl q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))
  | Sum.inr u, Sum.inr v => instDecidableRelCycleAdj u v
  | Sum.inl _, Sum.inr _ => isFalse not_false
  | Sum.inr _, Sum.inl _ => isFalse not_false

private def triCycleGraph (t r' : ℕ) : SimpleGraph ((Fin t × Fin 3) ⊕ Fin r') where
  Adj := triCycleAdj t r'
  symm := ⟨by
    rintro (p | u) (q | v) h
    exacts [⟨h.1.symm, h.2.symm⟩, h.elim, h.elim, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro (p | u) h; exacts [h.2 rfl, h.1 rfl]⟩

@[simp]
private lemma triCycleGraph_adj {t r' : ℕ} (x y : (Fin t × Fin 3) ⊕ Fin r') :
    (triCycleGraph t r').Adj x y ↔ triCycleAdj t r' x y := Iff.rfl

private instance instDecidableRelTriCycleGraph (t r' : ℕ) :
    DecidableRel (triCycleGraph t r').Adj := instDecidableRelTriCycleAdj t r'

private lemma card_cycleAdj_four (u : Fin 4) :
    (Finset.univ.filter (cycleAdj u ·)).card = 2 := by revert u; decide
private lemma card_cycleAdj_five (u : Fin 5) :
    (Finset.univ.filter (cycleAdj u ·)).card = 2 := by revert u; decide

private lemma isRegularOfDegree_two_triCycleGraph {t r' : ℕ}
    (hr' : r' = 0 ∨ r' = 4 ∨ r' = 5) :
    (triCycleGraph t r').IsRegularOfDegree 2 := by
  rintro (⟨i, a⟩ | u)
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (triCycleGraph t r').neighborFinset (Sum.inl (i, a)) =
        (Finset.univ.erase a).map
          ⟨fun b : Fin 3 ↦ Sum.inl (i, b), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩ := by
      ext (⟨j, b⟩ | v)
      · simp only [SimpleGraph.mem_neighborFinset, triCycleGraph_adj, triCycleAdj, Finset.mem_map,
          Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun ⟨hij, hab⟩ ↦ ⟨b, hab.symm, by rw [hij]; rfl⟩,
          fun ⟨b', hb', h⟩ ↦ by cases h; exact ⟨rfl, hb'.symm⟩⟩
      · simp [triCycleAdj]
    rw [heq, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (triCycleGraph t r').neighborFinset (Sum.inr u) =
        (Finset.univ.filter (cycleAdj u ·)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (p | v) <;> simp [triCycleAdj]
    rw [heq, Finset.card_map]
    rcases hr' with rfl | rfl | rfl
    exacts [u.elim0, card_cycleAdj_four u, card_cycleAdj_five u]

private def thirdFin3 (a b : Fin 3) : Fin 3 :=
  ⟨(3 - (a.1 + b.1) % 3) % 3, Nat.mod_lt _ (by decide)⟩

private lemma thirdFin3_comm (a b : Fin 3) : thirdFin3 b a = thirdFin3 a b := by revert a b; decide
private lemma thirdFin3_ne_left : ∀ a b : Fin 3, a ≠ b → thirdFin3 a b ≠ a := by decide
private lemma thirdFin3_invol : ∀ a k : Fin 3, a ≠ k → thirdFin3 a (thirdFin3 a k) = k := by decide
private lemma exists_other_fin3 : ∀ a : Fin 3, ∃ k₁ k₂ : Fin 3, k₁ ≠ a ∧ k₂ ≠ a ∧ k₁ ≠ k₂ := by
  decide
private lemma eq_of_thirdFin3_eq :
    ∀ a b₁ b₂ : Fin 3, a ≠ b₁ → a ≠ b₂ → thirdFin3 a b₁ = thirdFin3 a b₂ → b₁ = b₂ := by decide
private lemma sym2_eq_of_thirdFin3_eq :
    ∀ a₁ b₁ a₂ b₂ : Fin 3, a₁ ≠ b₁ → a₂ ≠ b₂ →
      thirdFin3 a₁ b₁ = thirdFin3 a₂ b₂ → s(a₁, b₁) = s(a₂, b₂) := by decide

private def cycleEdgeIdx {r' : ℕ} (u v : Fin r') : ℕ :=
  if u.1 + v.1 = r' - 1 ∧ (u.1 = 0 ∨ v.1 = 0) then r' - 1 else min u.1 v.1

private lemma cycleEdgeIdx_comm {r' : ℕ} (u v : Fin r') : cycleEdgeIdx v u = cycleEdgeIdx u v := by
  simp only [cycleEdgeIdx, Nat.add_comm, or_comm, Nat.min_comm]
private lemma cycleEdgeIdx_lt_and_sym2_four :
    ∀ u v : Fin 4, cycleAdj u v → cycleEdgeIdx u v < 4 ∧
      s(u, v) = s((⟨cycleEdgeIdx u v % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4),
        ⟨(cycleEdgeIdx u v + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by decide
private lemma cycleEdgeIdx_lt_and_sym2_five :
    ∀ u v : Fin 5, cycleAdj u v → cycleEdgeIdx u v < 5 ∧
      s(u, v) = s((⟨cycleEdgeIdx u v % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5),
        ⟨(cycleEdgeIdx u v + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by decide
private lemma eq_of_cycleEdgeIdx_four :
    ∀ u v₁ v₂ : Fin 4, cycleAdj u v₁ → cycleAdj u v₂ →
      cycleEdgeIdx u v₁ = cycleEdgeIdx u v₂ → v₁ = v₂ := by decide
private lemma eq_of_cycleEdgeIdx_five :
    ∀ u v₁ v₂ : Fin 5, cycleAdj u v₁ → cycleAdj u v₂ →
      cycleEdgeIdx u v₁ = cycleEdgeIdx u v₂ → v₁ = v₂ := by decide

private def cycleIncFinset {r' : ℕ} (u : Fin r') : Finset ℕ :=
  (Finset.univ.filter (cycleAdj u ·)).image (cycleEdgeIdx u)

private lemma injective_cycleIncFinset_four : Function.Injective (@cycleIncFinset 4) := by decide
private lemma injective_cycleIncFinset_five : Function.Injective (@cycleIncFinset 5) := by decide

private def triCyclePairColor (t r' s : ℕ) :
    (Fin t × Fin 3) ⊕ Fin r' → (Fin t × Fin 3) ⊕ Fin r' → ℕ
  | Sum.inl (i, a), Sum.inl (j, b) => bibdColor (min i.1 j.1) (thirdFin3 a b)
  | Sum.inr u, Sum.inr v => 9 * s + 1 + cycleEdgeIdx u v
  | _, _ => 0

private lemma triCyclePairColor_comm (t r' s : ℕ) (x y : (Fin t × Fin 3) ⊕ Fin r') :
    triCyclePairColor t r' s y x = triCyclePairColor t r' s x y := by
  rcases x with ⟨i, a⟩ | u <;> rcases y with ⟨j, b⟩ | v <;>
    simp [triCyclePairColor, Nat.min_comm, thirdFin3_comm, cycleEdgeIdx_comm]

private def triCycleSym2Color (t r' s : ℕ) : Sym2 ((Fin t × Fin 3) ⊕ Fin r') → ℕ :=
  Sym2.lift ⟨triCyclePairColor t r' s, fun x y ↦ (triCyclePairColor_comm t r' s x y).symm⟩

private def triCycleLabeling (t r' s : ℕ) : (triCycleGraph t r').EdgeLabeling ℕ :=
  fun e ↦ triCycleSym2Color t r' s e.1

private lemma triCycleLabeling_mem_Icc {t r' s : ℕ} (ht : t ≤ 12 * s)
    (hr' : r' = 0 ∨ r' = 4 ∨ r' = 5) (e : (triCycleGraph t r').edgeSet) :
    triCycleLabeling t r' s e ∈ Finset.Icc 1 (9 * s + r') := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ x y =>
  have hadj : triCycleAdj t r' x y := (triCycleGraph t r').mem_edgeSet.mp he
  change triCyclePairColor t r' s x y ∈ Finset.Icc 1 (9 * s + r')
  rcases x with ⟨i, a⟩ | u <;> rcases y with ⟨j, b⟩ | v
  · exact Finset.mem_Icc.mpr ⟨bibdColor_pos _ _, (bibdColor_le ((Nat.min_le_left _ _).trans_lt
      (i.isLt.trans_le ht)) _).trans (Nat.le_add_right _ _)⟩
  · exact hadj.elim
  · exact hadj.elim
  · rw [Finset.mem_Icc]; dsimp only [triCyclePairColor]
    rcases hr' with rfl | rfl | rfl
    · exact u.elim0
    · have := (cycleEdgeIdx_lt_and_sym2_four u v hadj).1; omega
    · have := (cycleEdgeIdx_lt_and_sym2_five u v hadj).1; omega

private lemma isProperEdgeColoring_triCycleLabeling {t r' s : ℕ}
    (hr' : r' = 0 ∨ r' = 4 ∨ r' = 5) :
    (triCycleGraph t r').IsProperEdgeColoring (triCycleLabeling t r' s) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro x y₁ y₂ h₁ h₂ heq
  change triCyclePairColor t r' s x y₁ = triCyclePairColor t r' s x y₂ at heq
  rcases x with ⟨i, a⟩ | u
  · rcases y₁ with ⟨j₁, b₁⟩ | v₁; swap; · exact h₁.elim
    rcases y₂ with ⟨j₂, b₂⟩ | v₂; swap; · exact h₂.elim
    have hi₁ : i = j₁ := h₁.1; have hi₂ : i = j₂ := h₂.1; subst hi₁; subst hi₂
    dsimp only [triCyclePairColor] at heq; rw [Nat.min_self] at heq
    exact congrArg Sum.inl (Prod.ext rfl
      (eq_of_thirdFin3_eq a b₁ b₂ h₁.2 h₂.2 (bibdColor_injective i.1 heq)))
  · rcases y₁ with p₁ | v₁; · exact h₁.elim
    rcases y₂ with p₂ | v₂; · exact h₂.elim
    dsimp only [triCyclePairColor] at heq
    have hidx : cycleEdgeIdx u v₁ = cycleEdgeIdx u v₂ := by omega
    congr 1; rcases hr' with rfl | rfl | rfl
    exacts [u.elim0, eq_of_cycleEdgeIdx_four u v₁ v₂ h₁ h₂ hidx,
      eq_of_cycleEdgeIdx_five u v₁ v₂ h₁ h₂ hidx]

private lemma mem_incidentColorSet_inl {t r' s : ℕ} (i : Fin t) (a : Fin 3) (c : ℕ) :
    c ∈ (triCycleLabeling t r' s).incidentColorSet (Sum.inl (i, a)) ↔
      ∃ k : Fin 3, k ≠ a ∧ bibdColor i.1 k = c := by
  rw [EdgeLabeling.mem_incidentColorSet_iff]; constructor
  · rintro ⟨(⟨j, b⟩ | v), hadj, rfl⟩
    · have hij : i = j := hadj.1; subst hij
      refine ⟨thirdFin3 a b, thirdFin3_ne_left a b hadj.2, ?_⟩
      change bibdColor i.1 (thirdFin3 a b) = bibdColor (min i.1 i.1) (thirdFin3 a b)
      rw [Nat.min_self]
    · exact hadj.elim
  · rintro ⟨k, hka, rfl⟩
    refine ⟨Sum.inl (i, thirdFin3 a k), ⟨rfl, (thirdFin3_ne_left a k hka.symm).symm⟩, ?_⟩
    change bibdColor (min i.1 i.1) (thirdFin3 a (thirdFin3 a k)) = bibdColor i.1 k
    rw [Nat.min_self, thirdFin3_invol a k hka.symm]

private lemma mem_incidentColorSet_inr {t r' s : ℕ} (u : Fin r') (c : ℕ) :
    c ∈ (triCycleLabeling t r' s).incidentColorSet (Sum.inr u) ↔
      ∃ k ∈ cycleIncFinset u, 9 * s + 1 + k = c := by
  rw [EdgeLabeling.mem_incidentColorSet_iff]; constructor
  · rintro ⟨(p | v), hadj, rfl⟩
    · exact hadj.elim
    · exact ⟨cycleEdgeIdx u v, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, rfl⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨Sum.inr v, (Finset.mem_filter.mp hv).2, rfl⟩

private lemma injective_incidentColorSet_triCycleLabeling {t r' s : ℕ} (ht : t ≤ 12 * s)
    (hr' : r' = 0 ∨ r' = 4 ∨ r' = 5) :
    Function.Injective (triCycleLabeling t r' s).incidentColorSet := by
  have hdisj : ∀ (i : Fin t) (a : Fin 3) (u : Fin r'),
      (triCycleLabeling t r' s).incidentColorSet (Sum.inl (i, a)) ≠
        (triCycleLabeling t r' s).incidentColorSet (Sum.inr u) := fun i a u heq ↦ by
    obtain ⟨k₁, -, hk₁a, -, -⟩ := exists_other_fin3 a
    obtain ⟨k, -, hk⟩ := (mem_incidentColorSet_inr u _).mp
      (heq ▸ (mem_incidentColorSet_inl i a _).mpr ⟨k₁, hk₁a, rfl⟩)
    have := bibdColor_le (i.isLt.trans_le ht) k₁; omega
  rintro (⟨i₁, a₁⟩ | u₁) (⟨i₂, a₂⟩ | u₂) heq
  · obtain ⟨k₁, k₂, hk₁a, hk₂a, hk₁₂⟩ := exists_other_fin3 a₁
    obtain ⟨l₁, -, hl₁⟩ := (mem_incidentColorSet_inl i₂ a₂ _).mp
      (heq ▸ (mem_incidentColorSet_inl i₁ a₁ _).mpr ⟨k₁, hk₁a, rfl⟩)
    obtain ⟨l₂, -, hl₂⟩ := (mem_incidentColorSet_inl i₂ a₂ _).mp
      (heq ▸ (mem_incidentColorSet_inl i₁ a₁ _).mpr ⟨k₂, hk₂a, rfl⟩)
    have hm₁ : bibdColor i₁.1 k₁ ∈ bibdColorBlock i₁.1 ∩ bibdColorBlock i₂.1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hl₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hm₂ : bibdColor i₁.1 k₂ ∈ bibdColorBlock i₁.1 ∩ bibdColorBlock i₂.1 :=
      Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hl₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hcard := card_inter_bibdColorBlock_le_one (Fin.val_ne_of_ne hne)
      have hle := Finset.one_lt_card.mpr ⟨_, hm₁, _, hm₂, (bibdColor_injective i₁.1).ne hk₁₂⟩
      omega
    subst hi_eq
    have ha_eq : a₁ = a₂ := by
      by_contra hane
      obtain ⟨k, hka₂, hk⟩ := (mem_incidentColorSet_inl i₁ a₂ _).mp
        (heq ▸ (mem_incidentColorSet_inl i₁ a₁ _).mpr ⟨a₂, Ne.symm hane, rfl⟩)
      exact hka₂ (bibdColor_injective i₁.1 hk)
    rw [ha_eq]
  · exact (hdisj i₁ a₁ u₂ heq).elim
  · exact (hdisj i₂ a₂ u₁ heq.symm).elim
  · have hfin : cycleIncFinset u₁ = cycleIncFinset u₂ := by
      ext k; have hiff := Set.ext_iff.mp heq (9 * s + 1 + k)
      rw [mem_incidentColorSet_inr, mem_incidentColorSet_inr] at hiff
      exact ⟨fun hk ↦ by
          obtain ⟨k', hk', _⟩ := hiff.mp ⟨k, hk, rfl⟩; exact (by omega : k' = k) ▸ hk',
        fun hk ↦ by
          obtain ⟨k', hk', _⟩ := hiff.mpr ⟨k, hk, rfl⟩; exact (by omega : k' = k) ▸ hk'⟩
    congr 1; rcases hr' with rfl | rfl | rfl
    exacts [u₁.elim0, injective_cycleIncFinset_four hfin, injective_cycleIncFinset_five hfin]

private def vertTriIdx {t r' : ℕ} : (Fin t × Fin 3) ⊕ Fin r' → ℕ
  | Sum.inl p => p.1.1
  | Sum.inr _ => 0

private def sym2TriIdx {t r' : ℕ} : Sym2 ((Fin t × Fin 3) ⊕ Fin r') → ℕ :=
  Sym2.lift ⟨fun x y ↦ min (vertTriIdx x) (vertTriIdx y), fun _ _ ↦ Nat.min_comm _ _⟩

private lemma ncard_preimage_triCycleLabeling_le_four {t r' s : ℕ} (ht : t ≤ 12 * s)
    (hr' : r' = 0 ∨ r' = 4 ∨ r' = 5) (c : ℕ) :
    ((triCycleLabeling t r' s : (triCycleGraph t r').edgeSet → ℕ) ⁻¹' {c}).ncard ≤ 4 := by
  let φ : (triCycleGraph t r').edgeSet → ℕ := triCycleLabeling t r' s
  change (φ ⁻¹' {c}).ncard ≤ 4
  by_cases hc0 : c = 0
  · subst hc0
    have hemp : φ ⁻¹' {0} = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      have h0 : triCycleLabeling t r' s e = 0 := he
      have hmem := Finset.mem_Icc.mp (triCycleLabeling_mem_Icc ht hr' e); omega
    rw [hemp, Set.ncard_empty]; exact Nat.zero_le 4
  by_cases hcs : c ≤ 9 * s
  · let x₀ : Fin 9 := ⟨(c - 1) % 9, Nat.mod_lt _ (by decide)⟩
    rw [← card_filter_mem_affinePlaneBlock x₀, ← Set.ncard_coe_finset]
    have htri : ∀ e : (triCycleGraph t r').edgeSet, φ e = c →
        ∃ (i : Fin t) (a b : Fin 3), a ≠ b ∧ e.1 = s(Sum.inl (i, a), Sum.inl (i, b)) ∧
          bibdColor i.1 (thirdFin3 a b) = c ∧ sym2TriIdx e.1 = i.1 ∧ i.1 / 12 = (c - 1) / 9 := by
      rintro ⟨e, he⟩ hcol; induction e using Sym2.ind with | _ x y =>
      have hadj : triCycleAdj t r' x y := (triCycleGraph t r').mem_edgeSet.mp he
      change triCyclePairColor t r' s x y = c at hcol
      rcases x with ⟨i, a⟩ | u <;> rcases y with ⟨j, b⟩ | v
      · have hij : i = j := hadj.1; subst hij
        dsimp only [triCyclePairColor] at hcol; rw [Nat.min_self] at hcol
        exact ⟨i, a, b, hadj.2, rfl, hcol, Nat.min_self i.1, by rw [← hcol, bibdColor_div_eq]⟩
      · exact hadj.elim
      · exact hadj.elim
      · dsimp only [triCyclePairColor] at hcol; omega
    refine Set.ncard_le_ncard_of_injOn
      (fun e ↦ (⟨sym2TriIdx e.1 % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12)) ?_ ?_ (Set.toFinite _)
    · intro e he
      obtain ⟨i, a, b, -, -, hcol, hidx, -⟩ := htri e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hidx]
      have hmem := bibdColor_mod_mem i.1 (thirdFin3 a b); rwa [hcol] at hmem
    · intro e₁ he₁ e₂ he₂ hmod
      obtain ⟨i₁, a₁, b₁, hab₁, hs₁, hcol₁, hidx₁, hdiv₁⟩ := htri e₁ he₁
      obtain ⟨i₂, a₂, b₂, hab₂, hs₂, hcol₂, hidx₂, hdiv₂⟩ := htri e₂ he₂
      have hmod' : i₁.1 % 12 = i₂.1 % 12 := by
        simpa only [hidx₁, hidx₂] using congrArg Fin.val hmod
      have hi_eq : i₁ = i₂ := Fin.ext (by omega); subst hi_eq
      have hsym := sym2_eq_of_thirdFin3_eq a₁ b₁ a₂ b₂ hab₁ hab₂
        (bibdColor_injective i₁.1 (hcol₁.trans hcol₂.symm))
      apply Subtype.ext; rw [hs₁, hs₂]
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
  · have hinr : ∀ e : (triCycleGraph t r').edgeSet, φ e = c →
        ∃ u v : Fin r', cycleAdj u v ∧ e.1 = s(Sum.inr u, Sum.inr v) ∧
          9 * s + 1 + cycleEdgeIdx u v = c := by
      rintro ⟨e, he⟩ hcol; induction e using Sym2.ind with | _ x y =>
      have hadj : triCycleAdj t r' x y := (triCycleGraph t r').mem_edgeSet.mp he
      change triCyclePairColor t r' s x y = c at hcol
      rcases x with ⟨i, a⟩ | u <;> rcases y with ⟨j, b⟩ | v
      · dsimp only [triCyclePairColor] at hcol
        have := bibdColor_le ((Nat.min_le_left i.1 j.1).trans_lt (i.isLt.trans_le ht))
          (thirdFin3 a b)
        omega
      · exact hadj.elim
      · exact hadj.elim
      · exact ⟨u, v, hadj, rfl, hcol⟩
    refine ((Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {e₁ e₂} he₁ he₂ ↦ ?_).trans
      (by decide : 1 ≤ 4)
    obtain ⟨u₁, v₁, hadj₁, hs₁, hc₁⟩ := hinr e₁ he₁
    obtain ⟨u₂, v₂, hadj₂, hs₂, hc₂⟩ := hinr e₂ he₂
    have hidx : cycleEdgeIdx u₁ v₁ = cycleEdgeIdx u₂ v₂ := by omega
    have hsym : s(u₁, v₁) = s(u₂, v₂) := by
      rcases hr' with rfl | rfl | rfl
      · exact u₁.elim0
      · rw [(cycleEdgeIdx_lt_and_sym2_four u₁ v₁ hadj₁).2,
          (cycleEdgeIdx_lt_and_sym2_four u₂ v₂ hadj₂).2, hidx]
      · rw [(cycleEdgeIdx_lt_and_sym2_five u₁ v₁ hadj₁).2,
          (cycleEdgeIdx_lt_and_sym2_five u₂ v₂ hadj₂).2, hidx]
    apply Subtype.ext; rw [hs₁, hs₂]
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]

private def numTriangles (m : ℕ) : ℕ := if (2 * m) % 3 = 0 then (2 * m) / 3 else (2 * m) / 3 - 1
private def remCycleLen (m : ℕ) : ℕ := if (2 * m) % 3 = 0 then 0 else (2 * m) % 3 + 3

/-- Every finite vertex type `V` of even cardinality `2 * m` with `20 ≤ m ≤ d` admits a
`2`-regular simple graph `Q` and a vertex-distinguishing `(d + 2)`-edge coloring `φ_Q` using each
color on at most `4` edges and using at most `(d + 2) / 2 + 20` colors in total. -/
theorem exists_vd_two_regular_precoloring {V : Type u} [Fintype V]
    {m d : ℕ} (hcardV : Fintype.card V = 2 * m) (hm : 20 ≤ m) (hd : m ≤ d) :
    ∃ (Q : SimpleGraph V) (_ : DecidableRel Q.Adj) (φ_Q : Q.EdgeLabeling ℕ),
      Q.IsRegularOfDegree 2 ∧
      Q.IsVDEdgeKColoring (d + 2) φ_Q ∧
      (∀ c : ℕ, ((φ_Q : Q.edgeSet → ℕ) ⁻¹' {c}).ncard ≤ 4) ∧
      (Set.range (φ_Q : Q.edgeSet → ℕ)).ncard ≤ (d + 2) / 2 + 20 := by
  classical
  have hr' : remCycleLen m = 0 ∨ remCycleLen m = 4 ∨ remCycleLen m = 5 := by
    unfold remCycleLen; split_ifs <;> omega
  have ht_le : numTriangles m ≤ 12 * ((2 * m) / 36 + 1) := by
    unfold numTriangles; split_ifs <;> omega
  have hpal_le : 9 * ((2 * m) / 36 + 1) + remCycleLen m ≤ d + 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm21
    · have : 9 * ((2 * 20) / 36 + 1) + remCycleLen 20 = 22 := by decide
      omega
    · unfold remCycleLen; split_ifs <;> omega
  have himg_le : 9 * ((2 * m) / 36 + 1) + remCycleLen m ≤ (d + 2) / 2 + 20 := by
    unfold remCycleLen; split_ifs <;> omega
  let t := numTriangles m; let r' := remCycleLen m; let s := (2 * m) / 36 + 1
  have hcardW : Fintype.card ((Fin t × Fin 3) ⊕ Fin r') = Fintype.card V := by
    rw [hcardV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    change numTriangles m * 3 + remCycleLen m = 2 * m; unfold numTriangles remCycleLen
    split_ifs <;> omega
  let eW : V ≃ (Fin t × Fin 3) ⊕ Fin r' := Fintype.equivOfCardEq hcardW.symm
  let Q₀ := triCycleGraph t r'; let φ₀ := triCycleLabeling t r' s
  let Q : SimpleGraph V := Q₀.comap eW
  let decQ : DecidableRel Q.Adj := fun u v ↦ instDecidableRelTriCycleGraph t r' (eW u) (eW v)
  let isoQ : Q ≃g Q₀ := SimpleGraph.Iso.comap eW Q₀
  let φ_Q : Q.EdgeLabeling ℕ := φ₀.pullback isoQ.toHom
  have hVD₀ : Q₀.IsVDEdgeKColoring (d + 2) φ₀ := by
    rw [SimpleGraph.isVDEdgeKColoring_iff, SimpleGraph.isEdgeKColoring_iff]
    refine ⟨⟨isProperEdgeColoring_triCycleLabeling hr', fun e ↦ ?_⟩,
      injective_incidentColorSet_triCycleLabeling ht_le hr'⟩
    have hmem := Finset.mem_Icc.mp (triCycleLabeling_mem_Icc ht_le hr' e)
    exact ⟨hmem.1, hmem.2.trans hpal_le⟩
  refine ⟨Q, decQ, φ_Q, ?_, (isoQ.isVDEdgeKColoring_pullback_iff (d + 2) φ₀).mpr hVD₀, ?_, ?_⟩
  · intro v; let _ : DecidableRel Q.Adj := decQ
    rw [← Q.card_neighborFinset_eq_degree, ← isRegularOfDegree_two_triCycleGraph hr' (eW v),
      ← Q₀.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun u _ ↦ eW u)
      (fun u hu ↦ (Q₀.mem_neighborFinset _ _).mpr ((Q.mem_neighborFinset _ _).mp hu))
      (fun _ _ _ _ h ↦ eW.injective h)
      (fun w hw ↦ ⟨eW.symm w, (Q.mem_neighborFinset _ _).mpr
        (by simpa [Q] using (Q₀.mem_neighborFinset _ _).mp hw), eW.apply_symm_apply w⟩)
  · intro c
    refine le_trans (le_of_eq ?_) (ncard_preimage_triCycleLabeling_le_four ht_le hr' c)
    refine Set.ncard_congr (fun e _ ↦ isoQ.mapEdgeSet e)
      (fun _ he ↦ he) (fun _ _ _ _ h ↦ isoQ.mapEdgeSet.injective h) fun e' he' ↦
      ⟨isoQ.mapEdgeSet.symm e', ?_, isoQ.mapEdgeSet.apply_symm_apply e'⟩
    change φ₀ (isoQ.toHom.mapEdgeSet (isoQ.mapEdgeSet.symm e')) = c
    have heq_edge : isoQ.toHom.mapEdgeSet (isoQ.mapEdgeSet.symm e') = e' :=
      isoQ.mapEdgeSet.apply_symm_apply e'
    exact heq_edge.symm ▸ he'
  · have hsub : Set.range (φ_Q : Q.edgeSet → ℕ) ⊆ ↑(Finset.Icc 1 (9 * s + r')) := by
      rintro _ ⟨e, rfl⟩
      exact Finset.mem_coe.mpr (triCycleLabeling_mem_Icc ht_le hr' (isoQ.toHom.mapEdgeSet e))
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]; exact himg_le

/-! ### 3. Augmented Multigraph `G* = G ⊕ Q` and Step 6 Complementation -/

/-- The loopless augmented multigraph `G* = G ⊕ Q` on vertex set `Set.univ`, having one `Sum.inl`
edge for each edge of `G` and one `Sum.inr` edge for each edge of `Q`. -/
def augmentedMultigraph {V : Type u} (G Q : SimpleGraph V) : Graph V (Sym2 V ⊕ Sym2 V) where
  vertexSet := Set.univ
  edgeSet := {e | match e with | Sum.inl s => s ∈ G.edgeSet | Sum.inr s => s ∈ Q.edgeSet}
  IsLink e x y := match e with
    | Sum.inl s => s = s(x, y) ∧ G.Adj x y
    | Sum.inr s => s = s(x, y) ∧ Q.Adj x y
  isLink_symm e _ := ⟨fun _ _ h ↦ by cases e <;> exact ⟨h.1.trans Sym2.eq_swap, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    cases e <;> {
      rcases Sym2.eq_iff.mp (h₁.1.symm.trans h₂.1) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl rfl, Or.inr rfl] }
  edge_mem_iff_exists_isLink e := by
    cases e with
    | inl s =>
      induction s using Sym2.ind with | _ a b =>
      exact ⟨fun h ↦ ⟨a, b, rfl, G.mem_edgeSet.mp h⟩, fun ⟨_, _, hs, h⟩ ↦ hs ▸ G.mem_edgeSet.mpr h⟩
    | inr s =>
      induction s using Sym2.ind with | _ a b =>
      exact ⟨fun h ↦ ⟨a, b, rfl, Q.mem_edgeSet.mp h⟩, fun ⟨_, _, hs, h⟩ ↦ hs ▸ Q.mem_edgeSet.mpr h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
private lemma mem_augEdgeSet_inl {V : Type u} {G Q : SimpleGraph V} {s : Sym2 V} :
    Sum.inl s ∈ E(augmentedMultigraph G Q) ↔ s ∈ G.edgeSet := Iff.rfl
@[simp]
private lemma mem_augEdgeSet_inr {V : Type u} {G Q : SimpleGraph V} {s : Sym2 V} :
    Sum.inr s ∈ E(augmentedMultigraph G Q) ↔ s ∈ Q.edgeSet := Iff.rfl
@[simp]
private lemma aug_isLink_inl {V : Type u} {G Q : SimpleGraph V} {s : Sym2 V} {x y : V} :
    (augmentedMultigraph G Q).IsLink (Sum.inl s) x y ↔ s = s(x, y) ∧ G.Adj x y := Iff.rfl
@[simp]
private lemma aug_isLink_inr {V : Type u} {G Q : SimpleGraph V} {s : Sym2 V} {x y : V} :
    (augmentedMultigraph G Q).IsLink (Sum.inr s) x y ↔ s = s(x, y) ∧ Q.Adj x y := Iff.rfl

/-- The augmented multigraph `augmentedMultigraph G Q` is loopless. -/
instance instLooplessAugmentedMultigraph {V : Type u} (G Q : SimpleGraph V) :
    (augmentedMultigraph G Q).Loopless where
  not_isLoopAt e x h := by cases e; exacts [G.loopless.irrefl x h.2, Q.loopless.irrefl x h.2]

private lemma aug_inc_inl {V : Type u} (G Q : SimpleGraph V) (s : Sym2 V) (v : V) :
    (augmentedMultigraph G Q).Inc (Sum.inl s) v ↔ s ∈ G.incidenceSet v := by
  refine ⟨fun ⟨w, hs, hadj⟩ ↦ ⟨hs ▸ G.mem_edgeSet.mpr hadj, hs ▸ Sym2.mem_mk_left v w⟩,
    fun ⟨he, hv⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv; exact ⟨w, rfl, G.mem_edgeSet.mp he⟩

private lemma aug_inc_inr {V : Type u} (G Q : SimpleGraph V) (s : Sym2 V) (v : V) :
    (augmentedMultigraph G Q).Inc (Sum.inr s) v ↔ s ∈ Q.incidenceSet v := by
  refine ⟨fun ⟨w, hs, hadj⟩ ↦ ⟨hs ▸ Q.mem_edgeSet.mpr hadj, hs ▸ Sym2.mem_mk_left v w⟩,
    fun ⟨he, hv⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv; exact ⟨w, rfl, Q.mem_edgeSet.mp he⟩

private lemma augmentedMultigraph_incidenceCount {V : Type u} [Fintype V]
    (G Q : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Q.Adj] (v : V) :
    (augmentedMultigraph G Q).incidenceCount v = G.degree v + Q.degree v := by
  classical
  rw [Graph.incidenceCount_def]
  have hset : (augmentedMultigraph G Q).incidenceSet v =
      Sum.inl '' G.incidenceSet v ∪ Sum.inr '' Q.incidenceSet v := by
    ext (s | s) <;> simp [Graph.mem_incidenceSet, aug_inc_inl, aug_inc_inr]
  have hdisj : Disjoint (Sum.inl '' G.incidenceSet v : Set (Sym2 V ⊕ Sym2 V))
      (Sum.inr '' Q.incidenceSet v) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ by cases h₁.trans h₂.symm
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  have hnc : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], (H.incidenceSet v).ncard = H.degree v :=
    fun H _ ↦ by
      rw [← H.coe_incidenceFinset v, Set.ncard_coe_finset, H.card_incidenceFinset_eq_degree]
  rw [hnc G, hnc Q]

private def augEdgeEquiv {V : Type u} (G Q : SimpleGraph V) :
    G.edgeSet ⊕ Q.edgeSet ≃ E(augmentedMultigraph G Q) where
  toFun | Sum.inl e => ⟨Sum.inl e.1, e.2⟩ | Sum.inr e => ⟨Sum.inr e.1, e.2⟩
  invFun | ⟨Sum.inl s, hs⟩ => Sum.inl ⟨s, hs⟩ | ⟨Sum.inr s, hs⟩ => Sum.inr ⟨s, hs⟩
  left_inv := by rintro (⟨s, hs⟩ | ⟨s, hs⟩) <;> rfl
  right_inv := by rintro ⟨s | s, hs⟩ <;> rfl

/-- Restriction of a coloring `φ` of `augmentedMultigraph G Q` to the `G`-edges (`Sum.inl`). -/
def restrictedEdgeLabeling {V : Type u} {G Q : SimpleGraph V}
    (φ : (augmentedMultigraph G Q).EdgeColoring ℕ) : G.EdgeLabeling ℕ :=
  fun e ↦ φ ⟨Sum.inl e.1, mem_augEdgeSet_inl.mpr e.2⟩

/-- **Incident-palette complementation**: if `G` is `d`-regular, `Q` is `2`-regular, and `φ` is a
proper `(d + 2)`-edge coloring of `G* = G ⊕ Q` extending `φ_Q` on `Q`, then at every vertex `v` the
incident color set of `restrictedEdgeLabeling φ` on `G` equals
`Set.Icc 1 (d + 2) \ φ_Q.incidentColorSet v`. -/
theorem restrictedEdgeLabeling_incidentColorSet {V : Type u} [Fintype V]
    {d : ℕ} {G Q : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Q.Adj]
    (hregG : G.IsRegularOfDegree d) (hregQ : Q.IsRegularOfDegree 2)
    (φ_Q : Q.EdgeLabeling ℕ) (φ : (augmentedMultigraph G Q).EdgeColoring ℕ)
    (hpal : ∀ e : E(augmentedMultigraph G Q), φ e ∈ Finset.Icc 1 (d + 2))
    (hext : ∀ (s : Sym2 V) (hsQ : s ∈ Q.edgeSet) (hsE : Sum.inr s ∈ E(augmentedMultigraph G Q)),
      φ ⟨Sum.inr s, hsE⟩ = φ_Q ⟨s, hsQ⟩) (v : V) :
    (restrictedEdgeLabeling φ).incidentColorSet v =
      Set.Icc 1 (d + 2) \ φ_Q.incidentColorSet v := by
  classical
  let Gstar := augmentedMultigraph G Q
  let _ : Fintype E(Gstar) := Fintype.ofEquiv _ (augEdgeEquiv G Q)
  let incS : Finset E(Gstar) := Finset.univ.filter fun e : E(Gstar) ↦ Gstar.Inc e.1 v
  have hcard_incS : incS.card = d + 2 := by
    rw [Graph.card_filter_inc_eq_incidenceCount Gstar v,
      augmentedMultigraph_incidenceCount G Q v, hregG v, hregQ v]
  have hinj_incS : Set.InjOn φ ↑incS := fun e₁ he₁ e₂ he₂ hcol ↦ by
    by_contra hne
    exact φ.ne_of_inc hne (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2 hcol
  have himg_eq : incS.image φ = Finset.Icc 1 (d + 2) :=
    Finset.eq_of_subset_of_card_le
      (fun _ hc ↦ by obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc; exact hpal e)
      (by rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injOn hinj_incS, hcard_incS])
  have hunion : (restrictedEdgeLabeling φ).incidentColorSet v ∪ φ_Q.incidentColorSet v =
      Set.Icc 1 (d + 2) := by
    rw [← Finset.coe_Icc, ← himg_eq]; ext c
    simp only [Set.mem_union, EdgeLabeling.mem_incidentColorSet_iff, EdgeLabeling.get_eq,
      restrictedEdgeLabeling, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, incS]
    exact ⟨by rintro (⟨u, hadj, rfl⟩ | ⟨u, hadj, rfl⟩); exacts [
        ⟨⟨Sum.inl s(v, u), mem_augEdgeSet_inl.mpr (G.mem_edgeSet.mpr hadj)⟩,
          ⟨u, aug_isLink_inl.mpr ⟨rfl, hadj⟩⟩, rfl⟩,
        ⟨⟨Sum.inr s(v, u), mem_augEdgeSet_inr.mpr (Q.mem_edgeSet.mpr hadj)⟩,
          ⟨u, aug_isLink_inr.mpr ⟨rfl, hadj⟩⟩, hext _ (Q.mem_edgeSet.mpr hadj) _⟩],
      by rintro ⟨⟨s | s, hs⟩, ⟨u, hlink⟩, rfl⟩
         · obtain ⟨rfl, hadj⟩ := aug_isLink_inl.mp hlink; exact Or.inl ⟨u, hadj, rfl⟩
         · obtain ⟨rfl, hadj⟩ := aug_isLink_inr.mp hlink
           exact Or.inr ⟨u, hadj, (hext _ (mem_augEdgeSet_inr.mp hs) hs).symm⟩⟩
  have hdisj : ∀ c ∈ (restrictedEdgeLabeling φ).incidentColorSet v,
      c ∉ φ_Q.incidentColorSet v := fun c hcG hcQ ↦ by
    obtain ⟨u₁, h₁, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hcG
    obtain ⟨u₂, h₂, hget₂⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hcQ
    let eG : E(Gstar) := ⟨Sum.inl s(v, u₁), mem_augEdgeSet_inl.mpr (G.mem_edgeSet.mpr h₁)⟩
    let eQ : E(Gstar) := ⟨Sum.inr s(v, u₂), mem_augEdgeSet_inr.mpr (Q.mem_edgeSet.mpr h₂)⟩
    have hcol : φ eG = φ eQ :=
      hget₂.symm.trans (hext _ (Q.mem_edgeSet.mpr h₂) _).symm
    exact φ.ne_of_inc (fun h ↦ by cases congrArg Subtype.val h)
      ⟨u₁, aug_isLink_inl.mpr ⟨rfl, h₁⟩⟩ ⟨u₂, aug_isLink_inr.mpr ⟨rfl, h₂⟩⟩ hcol
  ext c; have hu := Set.ext_iff.mp hunion c; simp only [Set.mem_union, Set.mem_sdiff] at hu ⊢
  exact ⟨fun hc ↦ ⟨hu.mp (Or.inl hc), hdisj c hc⟩,
    fun ⟨hcI, hnotQ⟩ ↦ (hu.mpr hcI).resolve_right hnotQ⟩

/-- Augmented multigraph and precoloring package for vertex-distinguishing `(d + 2)`-edge colorings:
given a `d`-regular graph `G` on `2 * m` vertices (`20 ≤ m ≤ d`), constructs the loopless
`(d + 2)`-regular augmented multigraph `Gstar = G ⊕ Q`, its `Q`-edge subset `E_Q`, and the BIBD
precoloring `φ₀ : E_Q → ℕ` such that any proper `(d + 2)`-edge coloring of `Gstar` extending `φ₀`
restricts on `G` to a vertex-distinguishing `(d + 2)`-edge coloring. -/
theorem exists_vd_augmented_setup {V : Type u} [Fintype V]
    {m d : ℕ} (hcardV : Fintype.card V = 2 * m) (hm : 20 ≤ m) (hd : m ≤ d)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree d) :
    ∃ (Gstar : Graph V (Sym2 V ⊕ Sym2 V)) (_ : Gstar.Loopless)
      (_ : Fintype E(Gstar)) (_ : DecidableEq E(Gstar))
      (E_Q : Finset E(Gstar)) (φ₀ : E_Q → ℕ),
      V(Gstar) = Set.univ ∧
      (∀ v : V, Gstar.incidenceCount v = d + 2) ∧
      (∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
        ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂) ∧
      (∀ v : V, (by classical exact (E_Q.filter fun e ↦ Gstar.Inc e.1 v).card) ≤ 3) ∧
      (∀ e : E_Q, φ₀ e ∈ Finset.Icc 1 (d + 2)) ∧
      (∀ e₁ e₂ : E_Q, ∀ v : V, e₁ ≠ e₂ →
        Gstar.Inc e₁.1.1 v → Gstar.Inc e₂.1.1 v → φ₀ e₁ ≠ φ₀ e₂) ∧
      (∀ c : ℕ, (Finset.univ.filter fun e : E_Q ↦ φ₀ e = c).card ≤ 4) ∧
      (Finset.univ.image φ₀).card ≤ (d + 2) / 2 + 20 ∧
      ∀ φ : Gstar.EdgeColoring ℕ,
        (∀ e : E(Gstar), φ e ∈ Finset.Icc 1 (d + 2)) →
        (∀ e : E_Q, φ e.1 = φ₀ e) →
        ∃ ψ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring (d + 2) ψ := by
  classical
  obtain ⟨Q, decQ, φ_Q, hregQ, hVD_Q, hmultQ, himgQ⟩ :=
    exists_vd_two_regular_precoloring hcardV hm hd
  let _ : DecidableRel Q.Adj := decQ
  let Gstar := augmentedMultigraph G Q
  let finE : Fintype E(Gstar) := Fintype.ofEquiv _ (augEdgeEquiv G Q)
  let _ : Fintype E(Gstar) := finE
  let decE : DecidableEq E(Gstar) := inferInstance
  let qEmb : Q.edgeSet ↪ E(Gstar) :=
    ⟨fun e ↦ ⟨Sum.inr e.1, mem_augEdgeSet_inr.mpr e.2⟩,
      fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))⟩
  let E_Q : Finset E(Gstar) := Finset.univ.map qEmb
  have hmem_inr : ∀ s hs, (⟨Sum.inr s, hs⟩ : E(Gstar)) ∈ E_Q := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, mem_augEdgeSet_inr.mp hs⟩, Finset.mem_univ _, rfl⟩
  let qEquiv : Q.edgeSet ≃ E_Q := Equiv.ofBijective
    (fun e ↦ ⟨qEmb e, Finset.mem_map_of_mem qEmb (Finset.mem_univ e)⟩)
    ⟨fun _ _ h ↦ qEmb.injective (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp he; exact ⟨a, rfl⟩⟩
  let φ₀ : E_Q → ℕ := fun e ↦ φ_Q (qEquiv.symm e)
  refine ⟨Gstar, instLooplessAugmentedMultigraph G Q, finE, decE, E_Q, φ₀, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro v; rw [augmentedMultigraph_incidenceCount G Q v, hreg v, hregQ v]
  · rintro ⟨s₁ | s₁, hs₁⟩ ⟨s₂ | s₂, hs₂⟩ h₁ h₂ x y hl₁ hl₂
    · exact Subtype.ext (congrArg Sum.inl
        ((aug_isLink_inl.mp hl₁).1.trans (aug_isLink_inl.mp hl₂).1.symm))
    · exact (h₂ (hmem_inr s₂ hs₂)).elim
    · exact (h₁ (hmem_inr s₁ hs₁)).elim
    · exact (h₁ (hmem_inr s₁ hs₁)).elim
  · intro v
    rw [show E_Q = Finset.univ.map qEmb from rfl, Finset.filter_map, Finset.card_map]
    have hbij : (Finset.univ.filter (((fun e : E(Gstar) ↦ Gstar.Inc e.1 v) ∘ qEmb))).card =
        (Q.incidenceFinset v).card :=
      Finset.card_bij (fun e _ ↦ e.1)
        (fun e he ↦ Q.mem_incidenceFinset.mpr
          ((aug_inc_inr G Q e.1 v).mp (Finset.mem_filter.mp he).2))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Q.mem_incidenceFinset.mp hs).1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (aug_inc_inr G Q s v).mpr (Q.mem_incidenceFinset.mp hs)⟩, rfl⟩)
    rw [hbij, Q.card_incidenceFinset_eq_degree, hregQ v]; decide
  · intro e; exact Finset.mem_Icc.mpr (hVD_Q.isEdgeKColoring.mem_Icc (qEquiv.symm e))
  · intro e₁ e₂ v hne hinc₁ hinc₂ hcol
    apply hne (qEquiv.symm.injective _)
    refine hVD_Q.isProperEdgeColoring.injOn_incidenceSet v ?_ ?_ hcol
    · have hq₁ : qEmb (qEquiv.symm e₁) = e₁.1 := congrArg Subtype.val (qEquiv.apply_symm_apply e₁)
      rw [← hq₁] at hinc₁; exact (aug_inc_inr G Q _ v).mp hinc₁
    · have hq₂ : qEmb (qEquiv.symm e₂) = e₂.1 := congrArg Subtype.val (qEquiv.apply_symm_apply e₂)
      rw [← hq₂] at hinc₂; exact (aug_inc_inr G Q _ v).mp hinc₂
  · intro c; rw [← Set.ncard_coe_finset]; refine le_trans (le_of_eq ?_) (hmultQ c)
    refine Set.ncard_congr (fun e _ ↦ qEquiv.symm e)
      (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)
      (fun _ _ _ _ h ↦ qEquiv.symm.injective h) fun e' he' ↦
      ⟨qEquiv e', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        qEquiv.symm_apply_apply e'⟩
    change φ_Q (qEquiv.symm (qEquiv e')) = c; rw [qEquiv.symm_apply_apply]; exact he'
  · rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (Set.finite_range (φ_Q : Q.edgeSet → ℕ))).trans himgQ
    intro c hc; obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    exact ⟨qEquiv.symm e, rfl⟩
  · intro φ hpal hext
    let ψ := restrictedEdgeLabeling φ
    have hextQ : ∀ (s : Sym2 V) (hsQ : s ∈ Q.edgeSet) (hsE : Sum.inr s ∈ E(Gstar)),
        φ ⟨Sum.inr s, hsE⟩ = φ_Q ⟨s, hsQ⟩ := fun s hsQ _ ↦ by
      have h := hext (qEquiv ⟨s, hsQ⟩); dsimp only [φ₀] at h; rwa [qEquiv.symm_apply_apply] at h
    refine ⟨ψ, SimpleGraph.isVDEdgeKColoring_iff.mpr ⟨SimpleGraph.isEdgeKColoring_iff.mpr
      ⟨?_, fun e ↦ Finset.mem_Icc.mp (hpal ⟨Sum.inl e.1, mem_augEdgeSet_inl.mpr e.2⟩)⟩, ?_⟩⟩
    · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol; by_contra hne
      let e₁ : E(Gstar) := ⟨Sum.inl s(v, w₁), mem_augEdgeSet_inl.mpr (G.mem_edgeSet.mpr h₁)⟩
      let e₂ : E(Gstar) := ⟨Sum.inl s(v, w₂), mem_augEdgeSet_inl.mpr (G.mem_edgeSet.mpr h₂)⟩
      have he_ne : e₁ ≠ e₂ := fun heq ↦ by
        rcases Sym2.eq_iff.mp (Sum.inl.inj (congrArg Subtype.val heq)) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hne rfl, hne rfl]
      exact φ.ne_of_inc he_ne ⟨w₁, aug_isLink_inl.mpr ⟨rfl, h₁⟩⟩
        ⟨w₂, aug_isLink_inl.mpr ⟨rfl, h₂⟩⟩ hcol
    · intro u v huv
      rw [restrictedEdgeLabeling_incidentColorSet hreg hregQ φ_Q φ hpal hextQ u,
        restrictedEdgeLabeling_incidentColorSet hreg hregQ φ_Q φ hpal hextQ v] at huv
      apply hVD_Q.injective_incidentColorSet
      have hsub_u := hVD_Q.isEdgeKColoring.incidentColorSet_subset_Icc u
      have hsub_v := hVD_Q.isEdgeKColoring.incidentColorSet_subset_Icc v
      ext c; have hdiff := Set.ext_iff.mp huv c; simp only [Set.mem_sdiff] at hdiff
      exact ⟨fun hcu ↦ Classical.byContradiction fun hcv ↦ (hdiff.mpr ⟨hsub_u hcu, hcv⟩).2 hcu,
        fun hcv ↦ Classical.byContradiction fun hcu ↦ (hdiff.mp ⟨hsub_v hcv, hcu⟩).2 hcv⟩

end Papers.arxiv_2412_05352
