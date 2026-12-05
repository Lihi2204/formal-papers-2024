module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Non-Binary Covering Codes for Low-Access Computations", arXiv:2405.05845 (v1),
   https://arxiv.org/abs/2405.05845v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AmalgamatedCovering

/-!
# Normal Covering Codes and `Fin`-Indexed Amalgamated Direct Sums

This module formalizes the `Fin`-indexed coordinate bridge to Section II-B of Vinayak Ramkumar,
Netanel Raviv, and Itzhak Tamo, *"Non-Binary
Covering Codes for Low-Access Computations"*, `arXiv:2405.05845v1`:

1. Reuses canonical `InformationTheory.coordSlice`, `InformationTheory.coordCoveringNorm`,
   `InformationTheory.IsAcceptableCoord`, `InformationTheory.IsNormalCode`,
   `InformationTheory.amalgamatedDirectSum`, and
   `InformationTheory.coveringRadius_amalgamatedDirectSum_le` from
   `PaperLib.InformationTheory.Coding.AmalgamatedCovering`.
2. Constructs `amalgamatedFinEquiv`, `finAmalgamatedWord`, and `finAmalgamatedDirectSum` aligning
   `InformationTheory.amalgamatedDirectSum U V (Fin.last m₁) 0` with `Fin (m₁ + m₂ + 1) → α`.
3. Transports covering-radius subadditivity (`coveringRadius_finAmalgamatedDirectSum_le`) and
   provides a non-normality witness `{0} ⊆ Fin 1 → ZMod 3`
   (`not_isAcceptableCoord_singleton_zero_zmod_three`).

## Main declarations
* `Papers.arxiv_2405_05845.amalgamatedFinEquiv`
* `Papers.arxiv_2405_05845.finAmalgamatedWord`
* `Papers.arxiv_2405_05845.finAmalgamatedDirectSum`
* `Papers.arxiv_2405_05845.mem_finAmalgamatedDirectSum`
* `Papers.arxiv_2405_05845.coveringRadius_finAmalgamatedDirectSum_le`
* `Papers.arxiv_2405_05845.coordCoveringNorm_singleton_zero_zmod_three`
* `Papers.arxiv_2405_05845.not_isAcceptableCoord_singleton_zero_zmod_three`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Section II-B (`\label{section:coverigncodes}`, lines 448–455): `amalgamatedFinEquiv`,
    `finAmalgamatedWord`, `finAmalgamatedDirectSum`, `coveringRadius_finAmalgamatedDirectSum_le`.

## Formalization Notes
None.
-/

public section

open Set

namespace Papers.arxiv_2405_05845

/-! ### Section II-B: `Fin`-Indexed Bridge for `InformationTheory.amalgamatedDirectSum` -/

section AmalgamatedFinBridge

/-- Equivalence identifying the abstract amalgamated coordinate set
`InformationTheory.AmalgamatedCoord (Fin (m₁ + 1)) (Fin (m₂ + 1)) (Fin.last m₁) 0` with the
contiguous index set `Fin (m₁ + m₂ + 1)`. -/
def amalgamatedFinEquiv (m₁ m₂ : ℕ) :
    InformationTheory.AmalgamatedCoord (Fin (m₁ + 1)) (Fin (m₂ + 1)) (Fin.last m₁) 0 ≃
      Fin (m₁ + m₂ + 1) where
  toFun
    | .inl x => ⟨x.1.1, by
        have hxlt := x.1.isLt
        have hxne : x.1.1 ≠ m₁ := fun h ↦ x.2 (Fin.ext h)
        omega⟩
    | .inr (.inl ()) => ⟨m₁, by omega⟩
    | .inr (.inr y) => ⟨m₁ + y.1.1, by
        have hylt := y.1.isLt
        omega⟩
  invFun i :=
    if h₁ : i.1 < m₁ then
      .inl ⟨⟨i.1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
    else if h₂ : i.1 = m₁ then
      .inr (.inl ())
    else
      .inr (.inr ⟨⟨i.1 - m₁, by have := i.isLt; omega⟩, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩)
  left_inv c := by
    rcases c with ⟨⟨x, hxlt⟩, hxne⟩ | ⟨⟨⟩ | ⟨⟨y, hylt⟩, hyne⟩⟩
    · have hne : x ≠ m₁ := fun h ↦ hxne (Fin.ext h)
      have hx_lt : x < m₁ := by omega
      simp [hx_lt]
    · simp
    · have hne : y ≠ 0 := fun h ↦ hyne (Fin.ext h)
      have hnot1 : ¬ m₁ + y < m₁ := by omega
      have hnot2 : m₁ + y ≠ m₁ := by omega
      simp only [hnot1, ↓reduceDIte, hnot2]
      congr 2; ext; dsimp; omega
  right_inv i := by
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · exact Fin.ext h₂.symm
    · exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem amalgamatedFinEquiv_symm_lt {m₁ m₂ : ℕ} (i : Fin (m₁ + m₂ + 1)) (h : i.1 < m₁) :
    (amalgamatedFinEquiv m₁ m₂).symm i =
      .inl ⟨⟨i.1, by omega⟩, fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega⟩ := by
  simp [amalgamatedFinEquiv, h]

@[simp, grind =]
theorem amalgamatedFinEquiv_symm_eq {m₁ m₂ : ℕ} (i : Fin (m₁ + m₂ + 1)) (h : i.1 = m₁) :
    (amalgamatedFinEquiv m₁ m₂).symm i = .inr (.inl ()) := by
  simp [amalgamatedFinEquiv, h]

@[simp, grind =]
theorem amalgamatedFinEquiv_symm_gt {m₁ m₂ : ℕ} (i : Fin (m₁ + m₂ + 1)) (h : m₁ < i.1) :
    (amalgamatedFinEquiv m₁ m₂).symm i =
      .inr (.inr ⟨⟨i.1 - m₁, by have := i.isLt; omega⟩, fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega⟩) := by
  have hnot1 : ¬ i.1 < m₁ := by omega
  have hnot2 : ¬ i.1 = m₁ := by omega
  simp [amalgamatedFinEquiv, hnot1, hnot2]

/-- The amalgamated word $(u, z, v) \in \alpha^{m_1 + m_2 + 1}$ formed from prefix
$u : \mathrm{Fin}\ m_1 \to \alpha$, shared middle symbol $z : \alpha$, and suffix
$v : \mathrm{Fin}\ m_2 \to \alpha$. -/
def finAmalgamatedWord {m₁ m₂ : ℕ} {α : Type*}
    (u : Fin m₁ → α) (z : α) (v : Fin m₂ → α) (i : Fin (m₁ + m₂ + 1)) : α :=
  if h₁ : i.1 < m₁ then u ⟨i.1, h₁⟩
  else if _h₂ : i.1 = m₁ then z
  else v ⟨i.1 - (m₁ + 1), by have := i.isLt; omega⟩

/-- Definitional expansion of `finAmalgamatedWord`. -/
theorem finAmalgamatedWord_def {m₁ m₂ : ℕ} {α : Type*}
    (u : Fin m₁ → α) (z : α) (v : Fin m₂ → α) (i : Fin (m₁ + m₂ + 1)) :
    finAmalgamatedWord u z v i =
      if h₁ : i.1 < m₁ then u ⟨i.1, h₁⟩
      else if _h₂ : i.1 = m₁ then z
      else v ⟨i.1 - (m₁ + 1), by have := i.isLt; omega⟩ := by rfl

/-- The `Fin`-indexed amalgamated direct sum
$\mathcal{U} \dotplus \mathcal{V} \subseteq \alpha^{m_1 + m_2 + 1}$ of codes
$U \subseteq \alpha^{m_1 + 1}$ and $V \subseteq \alpha^{m_2 + 1}$, defined as the coordinate
transport of `InformationTheory.amalgamatedDirectSum U V (Fin.last m₁) 0` along
`amalgamatedFinEquiv m₁ m₂`. -/
def finAmalgamatedDirectSum {m₁ m₂ : ℕ} {α : Type*}
    (U : Set (Fin (m₁ + 1) → α)) (V : Set (Fin (m₂ + 1) → α)) :
    Set (Fin (m₁ + m₂ + 1) → α) :=
  Equiv.piCongrLeft' (fun _ ↦ α) (amalgamatedFinEquiv m₁ m₂) ''
    InformationTheory.amalgamatedDirectSum U V (Fin.last m₁) 0

/-- Definitional expansion of `finAmalgamatedDirectSum`. -/
theorem finAmalgamatedDirectSum_def {m₁ m₂ : ℕ} {α : Type*}
    (U : Set (Fin (m₁ + 1) → α)) (V : Set (Fin (m₂ + 1) → α)) :
    finAmalgamatedDirectSum U V =
      Equiv.piCongrLeft' (fun _ ↦ α) (amalgamatedFinEquiv m₁ m₂) ''
        InformationTheory.amalgamatedDirectSum U V (Fin.last m₁) 0 := by rfl

private lemma finAmalgamatedWord_eq_piCongrLeft'_amalgGlue {m₁ m₂ : ℕ} {α : Type*}
    (u : Fin m₁ → α) (z : α) (v : Fin m₂ → α) :
    finAmalgamatedWord u z v =
      Equiv.piCongrLeft' (fun _ ↦ α) (amalgamatedFinEquiv m₁ m₂)
        (InformationTheory.amalgGlue (Fin.last m₁) 0 (Fin.snoc u z) (Fin.cons z v)) := by
  ext i
  simp only [Equiv.piCongrLeft'_apply, finAmalgamatedWord]
  by_cases h₁ : i.1 < m₁
  · simp only [h₁, ↓reduceDIte, amalgamatedFinEquiv_symm_lt i h₁, InformationTheory.amalgGlue_inl]
    have hcast : (⟨i.1, by omega⟩ : Fin (m₁ + 1)) = Fin.castSucc ⟨i.1, h₁⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h₂ : i.1 = m₁
    · rw [amalgamatedFinEquiv_symm_eq i h₂, InformationTheory.amalgGlue_star, Fin.snoc_last]
      split_ifs; rfl
    · have hgt : m₁ < i.1 := by omega
      simp only [h₁, ↓reduceDIte, h₂, amalgamatedFinEquiv_symm_gt i hgt,
        InformationTheory.amalgGlue_inr]
      have hsucc : (⟨i.1 - m₁, by have := i.isLt; omega⟩ : Fin (m₂ + 1)) =
          Fin.succ ⟨i.1 - (m₁ + 1), by have := i.isLt; omega⟩ := by
        ext; dsimp; omega
      rw [hsucc, Fin.cons_succ]

/-- Explicit characterization of membership in `finAmalgamatedDirectSum U V` matching
$\bigcup_{z \in \alpha} \{(u, z, v) \mid (u, z) \in U,\, (z, v) \in V\}$. -/
@[simp, grind =]
theorem mem_finAmalgamatedDirectSum {m₁ m₂ : ℕ} {α : Type*}
    {U : Set (Fin (m₁ + 1) → α)} {V : Set (Fin (m₂ + 1) → α)} {w : Fin (m₁ + m₂ + 1) → α} :
    w ∈ finAmalgamatedDirectSum U V ↔
      ∃ (u : Fin m₁ → α) (z : α) (v : Fin m₂ → α),
        Fin.snoc u z ∈ U ∧ Fin.cons z v ∈ V ∧ w = finAmalgamatedWord u z v := by
  constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    rw [InformationTheory.mem_amalgamatedDirectSum] at hw₀
    let cL := InformationTheory.amalgProjLeft (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀
    let cR := InformationTheory.amalgProjRight (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀
    refine ⟨Fin.init cL, w₀ (.inr (.inl ())), Fin.tail cR, ?_, ?_, ?_⟩
    · have hL : Fin.snoc (Fin.init cL) (w₀ (.inr (.inl ()))) = cL := by
        rw [← InformationTheory.amalgProjLeft_self (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀]
        exact Fin.snoc_init_self cL
      rw [hL]; exact hw₀.1
    · have hR : Fin.cons (w₀ (.inr (.inl ()))) (Fin.tail cR) = cR := by
        rw [← InformationTheory.amalgProjRight_self (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀]
        exact Fin.cons_self_tail cR
      rw [hR]; exact hw₀.2
    · rw [finAmalgamatedWord_eq_piCongrLeft'_amalgGlue]
      have hL : Fin.snoc (Fin.init cL) (w₀ (.inr (.inl ()))) = cL := by
        rw [← InformationTheory.amalgProjLeft_self (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀]
        exact Fin.snoc_init_self cL
      have hR : Fin.cons (w₀ (.inr (.inl ()))) (Fin.tail cR) = cR := by
        rw [← InformationTheory.amalgProjRight_self (Fin.last m₁) (0 : Fin (m₂ + 1)) w₀]
        exact Fin.cons_self_tail cR
      rw [hL, hR, InformationTheory.amalgGlue_amalgProjLeft_amalgProjRight]
  · rintro ⟨u, z, v, hu, hv, rfl⟩
    refine ⟨InformationTheory.amalgGlue (Fin.last m₁) 0 (Fin.snoc u z) (Fin.cons z v), ?_,
      (finAmalgamatedWord_eq_piCongrLeft'_amalgGlue u z v).symm⟩
    rw [InformationTheory.mem_amalgamatedDirectSum, InformationTheory.amalgProjLeft_amalgGlue,
      InformationTheory.amalgProjRight_amalgGlue _ _ (by simp)]
    exact ⟨hu, hv⟩

/-- **Amalgamated direct sum covering radius bound**: if the last coordinate of
$U \subseteq \alpha^{m_1 + 1}$ and the first coordinate of $V \subseteq \alpha^{m_2 + 1}$ are
acceptable (in the sense of `InformationTheory.IsAcceptableCoord`), then the `Fin`-indexed
amalgamated direct sum `finAmalgamatedDirectSum U V` has covering radius at most
$\mathrm{coveringRadius}(U) + \mathrm{coveringRadius}(V)$. -/
theorem coveringRadius_finAmalgamatedDirectSum_le {m₁ m₂ : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {U : Set (Fin (m₁ + 1) → α)} {V : Set (Fin (m₂ + 1) → α)}
    (hU : InformationTheory.IsAcceptableCoord U (Fin.last m₁))
    (hV : InformationTheory.IsAcceptableCoord V 0) :
    TauCeti.coveringRadius (finAmalgamatedDirectSum U V) ≤
      TauCeti.coveringRadius U + TauCeti.coveringRadius V := by
  rw [finAmalgamatedDirectSum_def, InformationTheory.coveringRadius_image_piCongrLeft']
  exact InformationTheory.coveringRadius_amalgamatedDirectSum_le hU hV

/-- Negative normality witness over `ZMod 3`: the singleton code $\{0\} \subseteq \mathbb{F}_3^1$
has empty coordinate slice at `1`, so its coordinate covering norm is `⊤` and it is not
acceptable. -/
theorem coordCoveringNorm_singleton_zero_zmod_three :
    InformationTheory.coordCoveringNorm ({0} : Set (Fin 1 → ZMod 3)) 0 = ⊤ := by
  refine InformationTheory.coordCoveringNorm_eq_top_of_slice_empty (a := (1 : ZMod 3)) ?_
  ext c
  simp only [InformationTheory.mem_coordSlice, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  decide

/-- Negative normality witness over `ZMod 3`: `{0} ⊆ Fin 1 → ZMod 3` is not acceptable. -/
theorem not_isAcceptableCoord_singleton_zero_zmod_three :
    ¬ InformationTheory.IsAcceptableCoord ({0} : Set (Fin 1 → ZMod 3)) 0 := by
  intro h
  have hle := h.2
  rw [coordCoveringNorm_singleton_zero_zmod_three] at hle
  exact WithTop.natCast_ne_top _ (top_le_iff.mp hle)

end AmalgamatedFinBridge

end Papers.arxiv_2405_05845
