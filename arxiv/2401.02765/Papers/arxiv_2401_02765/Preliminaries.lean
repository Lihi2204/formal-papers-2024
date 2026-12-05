module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subramanian Arumugam, Suresh Manjanath
   Hegde, Shashanka Kulamarva, "An improved upper bound for the domination number of a graph",
   arXiv:2401.02765, https://arxiv.org/abs/2401.02765, DOI:
   https://doi.org/10.1007/s12044-025-00850-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Bounds
public import PaperLib.Combinatorics.Domination.Independent

/-!
# Preliminaries, Maximum-Degree Lower Bound, and Domination Types

Formalization of the Section 1 square-root domination dichotomy, the Section 2 necessary
maximum-degree lower bound and $C_5$ sharpness witness, and the Section 2 domination type-I and
type-II classification from Subramanian Arumugam, Suresh Manjanath Hegde, and Shashanka Kulamarva,
*An improved upper bound for the domination number of a graph* (`arXiv:2401.02765`).

## Main declarations

- **Square-root domination dichotomy**:
  `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_or_compl`.
- **Maximum-degree lower bound and sharpness**:
  `Papers.arxiv_2401_02765.nat_ceil_sqrt_sub_one_le_maxDegree`,
  `Papers.arxiv_2401_02765.cycleGraphFive_maxDegree`,
  `Papers.arxiv_2401_02765.cycleGraphFive_dominationNumber`,
  `Papers.arxiv_2401_02765.cycleGraphFive_maxDegree_eq_ceil_sqrt_sub_one`,
  `Papers.arxiv_2401_02765.exists_sharp_ceil_sqrt_sub_one_eq_maxDegree`.
- **Domination type-I and type-II**: `Papers.arxiv_2401_02765.IsDomTypeI`,
  `Papers.arxiv_2401_02765.isDomTypeI_def`, `Papers.arxiv_2401_02765.isDomTypeI_iff`,
  `Papers.arxiv_2401_02765.iso_isDomTypeI_iff`, `Papers.arxiv_2401_02765.IsDomTypeII`,
  `Papers.arxiv_2401_02765.isDomTypeII_def`, `Papers.arxiv_2401_02765.isDomTypeII_iff`,
  `Papers.arxiv_2401_02765.isDomTypeII_iff_compl`,
  `Papers.arxiv_2401_02765.iso_isDomTypeII_iff`,
  `Papers.arxiv_2401_02765.isDomTypeI_or_isDomTypeII`.
- **Separation and hypothesis-sharpness witnesses**:
  `Papers.arxiv_2401_02765.isDomTypeI_top_fin_four`,
  `Papers.arxiv_2401_02765.not_isDomTypeII_top_fin_four`,
  `Papers.arxiv_2401_02765.not_isDomTypeI_bot_fin_four`,
  `Papers.arxiv_2401_02765.isDomTypeII_bot_fin_four`,
  `Papers.arxiv_2401_02765.isDomTypeI_cycleGraph_five`,
  `Papers.arxiv_2401_02765.isDomTypeII_cycleGraph_five`,
  `Papers.arxiv_2401_02765.botFinFour_maxDegree_lt_ceil_sqrt_sub_one`.

## Source correspondence

Corresponds to `Domination.tex` (`arXiv:2401.02765`):
- **Section 1 (`Domination.tex`, lines 47–109)**:
  - `\label{obs:GOrGCompHasLesserDom}` (`Domination.tex:77-79`):
    `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_or_compl`.
  - Existing Section 1 preliminaries already formalized in
    `PaperLib.Combinatorics.Domination.{Basic,Independent,StepDomination,Bounds}`,
    `PaperLib.Combinatorics.TotalDomination.Basic`,
    `PaperLib.Combinatorics.Irredundance.Basic`, and
    `PaperLib.Combinatorics.SuperDomination.Basic`:
    - $1 \le \gamma(G) \le |V(G)|$ and $\gamma(G) = |V(G)| \iff G = \overline{K_{|V(G)|}}$
      (`Domination.tex:63`): `SimpleGraph.one_le_dominationNumber_of_nonempty`,
      `SimpleGraph.dominationNumber_le_card`, `SimpleGraph.dominationNumber_eq_card_iff_eq_bot`.
    - Ore's upper bound (`Domination.tex:65-67`): `SimpleGraph.two_mul_dominationNumber_le_card`.
    - `\label{thm:JaegerDomProduct}` (`Domination.tex:71-73`):
      `SimpleGraph.dominationNumber_mul_compl_le_card`.
    - `\label{thm:DomBoundDelta}` (`Domination.tex:83-90`):
      `SimpleGraph.ceil_card_div_one_add_maxDegree_le_dominationNumber` and
      `SimpleGraph.dominationNumber_le_card_sub_maxDegree`.
    - `\label{thm:MinDomSetCondition}` (`Domination.tex:100-102`):
      `SimpleGraph.isMinimalDominatingSet_iff_forall_privateNeighborSet_nonempty` and
      `SimpleGraph.extPrivateNeighborSet_nonempty_of_isMinimalDominatingSet`.
    - `\label{thm:DiaMoreThan2InComImpliesDomLessThan3}` (`Domination.tex:106-108`):
      `SimpleGraph.diam_le_two_of_three_le_compl_dominationNumber`.
  - Total and connected domination (`Domination.tex:52-59`):
    `SimpleGraph.totalDominationNumber` (`PaperLib.Combinatorics.TotalDomination.Basic`) and
    `SimpleGraph.connectedDominationNumber` (`PaperLib.Combinatorics.Domination.StepDomination`).
  - Complementary self-centered graphs $\mathrm{SCC}(t)$ and $C_5 \in \mathrm{SCC}(2)$
    (`Domination.tex:298-305, 333`): `SimpleGraph.IsCompSelfCentered`,
    `SimpleGraph.isCompSelfCentered_cycleGraph_five`.
- **Section 2 (`Domination.tex`, lines 113–123)**:
  - Necessary maximum-degree bound (`Domination.tex:113-120`):
    `Papers.arxiv_2401_02765.nat_ceil_sqrt_sub_one_le_maxDegree`.
  - Sharpness on $C_5$ (`Domination.tex:122`): `Papers.arxiv_2401_02765.cycleGraphFive_maxDegree`,
    `Papers.arxiv_2401_02765.cycleGraphFive_dominationNumber`,
    `Papers.arxiv_2401_02765.cycleGraphFive_maxDegree_eq_ceil_sqrt_sub_one`,
    `Papers.arxiv_2401_02765.exists_sharp_ceil_sqrt_sub_one_eq_maxDegree`.
- **Section 2 (`Domination.tex`, lines 307–311)**:
  - Domination type-I and type-II definitions and dichotomy:
    `Papers.arxiv_2401_02765.IsDomTypeI`, `Papers.arxiv_2401_02765.IsDomTypeII`,
    `Papers.arxiv_2401_02765.isDomTypeI_or_isDomTypeII`, together with the isomorphism API and
    separation witnesses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02765

open SimpleGraph

/-! ### 1. Square-Root Domination Dichotomy -/

section SquareRootDichotomy

variable {V : Type*}

/-- Every finite graph `G` satisfies either $\gamma(G) \le \lfloor\sqrt{|V(G)|}\rfloor$ or
$\gamma(\overline{G}) \le \lfloor\sqrt{|V(G)|}\rfloor$. -/
theorem dominationNumber_le_sqrt_or_compl [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ Nat.sqrt (Fintype.card V) ∨
      Gᶜ.dominationNumber ≤ Nat.sqrt (Fintype.card V) := by
  rcases le_total G.dominationNumber Gᶜ.dominationNumber with h | h
  · exact Or.inl <| Nat.le_sqrt.mpr <|
      (Nat.mul_le_mul_left _ h).trans G.dominationNumber_mul_compl_le_card
  · exact Or.inr <| Nat.le_sqrt.mpr <|
      (Nat.mul_le_mul_right _ h).trans G.dominationNumber_mul_compl_le_card

end SquareRootDichotomy

/-! ### 2. Maximum-Degree Lower Bound and $C_5$ Sharpness -/

section MaxDegreeBound

variable {V : Type*}

/-- A finite graph `G` on at least `2` vertices with
$\gamma(G) \le \lfloor\sqrt{|V(G)|}\rfloor$ satisfies
$\lceil\sqrt{|V(G)|}\rceil - 1 \le \Delta(G)$. -/
theorem nat_ceil_sqrt_sub_one_le_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hdom : G.dominationNumber ≤ Nat.sqrt (Fintype.card V)) :
    Nat.ceil (Real.sqrt (Fintype.card V)) - 1 ≤ G.maxDegree := by
  set n := Fintype.card V
  set k := Nat.sqrt n
  have hk_pos : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have hcard_le : n ≤ k * (1 + G.maxDegree) :=
    G.card_le_dominationNumber_mul_one_add_maxDegree.trans (Nat.mul_le_mul_right _ hdom)
  rcases eq_or_lt_of_le (Nat.sqrt_le n) with hsq | hlt
  · have hreal : Real.sqrt (n : ℝ) = (k : ℝ) := by
      have hcast : (n : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast by rw [← hsq, sq]
      rw [hcast, Real.sqrt_sq (Nat.cast_nonneg k)]
    rw [hreal, Nat.ceil_natCast]
    have hk_le : k ≤ 1 + G.maxDegree := Nat.le_of_mul_le_mul_left (hsq.trans_le hcard_le) hk_pos
    omega
  · have hlt_succ : n ≤ (k + 1) ^ 2 := (Nat.lt_succ_sqrt n).le.trans_eq (sq (k + 1)).symm
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_left (Nat.cast_nonneg _) |>.mpr (by exact_mod_cast hlt_succ)
    have hceil_le : Nat.ceil (Real.sqrt (n : ℝ)) ≤ k + 1 := Nat.ceil_le.mpr hsqrt_le
    have hk_lt : k < 1 + G.maxDegree :=
      Nat.lt_of_mul_lt_mul_left (hlt.trans_le hcard_le)
    omega

/-- The 5-cycle `cycleGraph 5` has maximum degree `2`. -/
theorem cycleGraphFive_maxDegree : (cycleGraph 5).maxDegree = 2 :=
  IsRegularOfDegree.maxDegree_eq (cycleGraph 5)
    fun v ↦ cycleGraph_degree_three_le (n := 2) (v := v)

/-- The 5-cycle `cycleGraph 5` has domination number `2`. -/
theorem cycleGraphFive_dominationNumber : (cycleGraph 5).dominationNumber = 2 := by
  have hdom : (cycleGraph 5).IsDominatingSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro u hu
    fin_cases u
    · simp at hu
    · exact ⟨0, by simp, by decide⟩
    · simp at hu
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
  have hle : (cycleGraph 5).dominationNumber ≤ 2 :=
    ((cycleGraph 5).dominationNumber_le_of_isDominatingSet hdom).trans (by decide)
  have hge := (cycleGraph 5).card_le_dominationNumber_mul_one_add_maxDegree
  rw [cycleGraphFive_maxDegree, Fintype.card_fin] at hge
  omega

/-- The 5-cycle `cycleGraph 5` satisfies $|V(C_5)| \ge 2$,
$\gamma(C_5) \le \lfloor\sqrt{|V(C_5)|}\rfloor$, and
$\Delta(C_5) = \lceil\sqrt{|V(C_5)|}\rceil - 1$. -/
theorem cycleGraphFive_maxDegree_eq_ceil_sqrt_sub_one :
    2 ≤ Fintype.card (Fin 5) ∧
      (cycleGraph 5).dominationNumber ≤ Nat.sqrt (Fintype.card (Fin 5)) ∧
      (cycleGraph 5).maxDegree = Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) - 1 := by
  have hceil : Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) = 3 := by
    rw [Fintype.card_fin, Nat.ceil_eq_iff (by decide)]
    refine ⟨?_, Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)⟩
    calc ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
      _ < Real.sqrt ((5 : ℕ) : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨by simp, ?_, ?_⟩
  · have hsq5 : Nat.sqrt 5 = 2 := Nat.sqrt_add_eq 2 (a := 1) (by decide)
    rw [cycleGraphFive_dominationNumber, Fintype.card_fin, hsq5]
  · rw [cycleGraphFive_maxDegree, hceil]

/-- Sharpness of `Papers.arxiv_2401_02765.nat_ceil_sqrt_sub_one_le_maxDegree`: there exists a
finite graph `G` on `Fin n` with $|V(G)| \ge 2$, $\gamma(G) \le \lfloor\sqrt{|V(G)|}\rfloor$, and
$\Delta(G) = \lceil\sqrt{|V(G)|}\rceil - 1$. -/
theorem exists_sharp_ceil_sqrt_sub_one_eq_maxDegree :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      2 ≤ Fintype.card (Fin n) ∧
        G.dominationNumber ≤ Nat.sqrt (Fintype.card (Fin n)) ∧
        G.maxDegree = Nat.ceil (Real.sqrt (Fintype.card (Fin n))) - 1 :=
  ⟨5, cycleGraph 5, inferInstance, cycleGraphFive_maxDegree_eq_ceil_sqrt_sub_one⟩

end MaxDegreeBound

/-! ### 3. Domination Type-I and Type-II -/

section DominationTypes

variable {V W : Type*}

/-- A finite graph `G` is in **domination type-I** if
$\gamma(G) \le \lfloor\sqrt{|V(G)|}\rfloor$. -/
def IsDomTypeI [Fintype V] (G : SimpleGraph V) : Prop :=
  G.dominationNumber ≤ Nat.sqrt (Fintype.card V)

lemma isDomTypeI_def [Fintype V] (G : SimpleGraph V) :
    IsDomTypeI G = (G.dominationNumber ≤ Nat.sqrt (Fintype.card V)) := rfl

@[simp, grind =]
lemma isDomTypeI_iff [Fintype V] (G : SimpleGraph V) :
    IsDomTypeI G ↔ G.dominationNumber ≤ Nat.sqrt (Fintype.card V) := Iff.rfl

lemma iso_isDomTypeI_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsDomTypeI G ↔ IsDomTypeI H := by
  rw [isDomTypeI_iff, isDomTypeI_iff, e.dominationNumber_eq, e.card_eq]

/-- A finite graph `G` is in **domination type-II** if its complement satisfies
$\gamma(\overline{G}) \le \lfloor\sqrt{|V(G)|}\rfloor$. -/
def IsDomTypeII [Fintype V] (G : SimpleGraph V) : Prop :=
  Gᶜ.dominationNumber ≤ Nat.sqrt (Fintype.card V)

lemma isDomTypeII_def [Fintype V] (G : SimpleGraph V) :
    IsDomTypeII G = (Gᶜ.dominationNumber ≤ Nat.sqrt (Fintype.card V)) := rfl

@[simp, grind =]
lemma isDomTypeII_iff [Fintype V] (G : SimpleGraph V) :
    IsDomTypeII G ↔ Gᶜ.dominationNumber ≤ Nat.sqrt (Fintype.card V) := Iff.rfl

lemma isDomTypeII_iff_compl [Fintype V] (G : SimpleGraph V) : IsDomTypeII G ↔ IsDomTypeI Gᶜ :=
  Iff.rfl

lemma iso_isDomTypeII_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsDomTypeII G ↔ IsDomTypeII H := by
  rw [isDomTypeII_iff, isDomTypeII_iff, e.compl.dominationNumber_eq, e.card_eq]

/-- Every finite graph belongs to domination type-I, domination type-II, or both. -/
theorem isDomTypeI_or_isDomTypeII [Fintype V] (G : SimpleGraph V) :
    IsDomTypeI G ∨ IsDomTypeII G :=
  dominationNumber_le_sqrt_or_compl G

end DominationTypes

/-! ### 4. Separation and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `Papers.arxiv_2401_02765.IsDomTypeI`: $K_4$ is in domination type-I. -/
theorem isDomTypeI_top_fin_four : IsDomTypeI (⊤ : SimpleGraph (Fin 4)) := by
  rw [isDomTypeI_iff, Fintype.card_fin]
  have hdom : (⊤ : SimpleGraph (Fin 4)).IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) :=
    fun u hu ↦ ⟨0, by simp, fun h ↦ hu (by simp [h])⟩
  have hle : (⊤ : SimpleGraph (Fin 4)).dominationNumber ≤ 1 :=
    ((⊤ : SimpleGraph (Fin 4)).dominationNumber_le_of_isDominatingSet hdom).trans (by decide)
  have hsq4 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  omega

/-- Negative witness for `Papers.arxiv_2401_02765.IsDomTypeII`: $K_4$ is not in domination
type-II. -/
theorem not_isDomTypeII_top_fin_four : ¬ IsDomTypeII (⊤ : SimpleGraph (Fin 4)) := by
  rw [isDomTypeII_iff_compl, compl_top, isDomTypeI_iff,
    ((⊥ : SimpleGraph (Fin 4)).dominationNumber_eq_card_iff_eq_bot).mpr rfl, Fintype.card_fin]
  have hsq4 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  omega

/-- Negative witness for `Papers.arxiv_2401_02765.IsDomTypeI`: $\overline{K_4}$ is not in
domination type-I. -/
theorem not_isDomTypeI_bot_fin_four : ¬ IsDomTypeI (⊥ : SimpleGraph (Fin 4)) := by
  rw [isDomTypeI_iff, ((⊥ : SimpleGraph (Fin 4)).dominationNumber_eq_card_iff_eq_bot).mpr rfl,
    Fintype.card_fin]
  have hsq4 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  omega

/-- Positive witness for `Papers.arxiv_2401_02765.IsDomTypeII`: $\overline{K_4}$ is in
domination type-II. -/
theorem isDomTypeII_bot_fin_four : IsDomTypeII (⊥ : SimpleGraph (Fin 4)) := by
  rw [isDomTypeII_iff_compl, compl_bot]
  exact isDomTypeI_top_fin_four

/-- Overlap witness: $C_5$ is in domination type-I. -/
theorem isDomTypeI_cycleGraph_five : IsDomTypeI (cycleGraph 5) := by
  rw [isDomTypeI_iff, cycleGraphFive_dominationNumber, Fintype.card_fin]
  have hsq5 : Nat.sqrt 5 = 2 := Nat.sqrt_add_eq 2 (a := 1) (by decide)
  omega

/-- Overlap witness: $C_5$ is in domination type-II. -/
theorem isDomTypeII_cycleGraph_five : IsDomTypeII (cycleGraph 5) := by
  rw [isDomTypeII_iff, Fintype.card_fin]
  have hdom : (cycleGraph 5)ᶜ.IsDominatingSet (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro u hu
    fin_cases u
    · simp at hu
    · simp at hu
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨0, by simp, by decide⟩
    · exact ⟨1, by simp, by decide⟩
  have hle : (cycleGraph 5)ᶜ.dominationNumber ≤ 2 :=
    ((cycleGraph 5)ᶜ.dominationNumber_le_of_isDominatingSet hdom).trans (by decide)
  have hsq5 : Nat.sqrt 5 = 2 := Nat.sqrt_add_eq 2 (a := 1) (by decide)
  omega

/-- Hypothesis-sharpness witness for
`Papers.arxiv_2401_02765.nat_ceil_sqrt_sub_one_le_maxDegree`: $\overline{K_4}$ satisfies
$\Delta(\overline{K_4}) < \lceil\sqrt{4}\rceil - 1$ (complementing
`Papers.arxiv_2401_02765.not_isDomTypeI_bot_fin_four`, since $|V(\overline{K_4})| = 4 \ge 2$). -/
theorem botFinFour_maxDegree_lt_ceil_sqrt_sub_one :
    (⊥ : SimpleGraph (Fin 4)).maxDegree < Nat.ceil (Real.sqrt (Fintype.card (Fin 4))) - 1 := by
  have hceil : Nat.ceil (Real.sqrt (Fintype.card (Fin 4))) = 2 := by
    rw [Fintype.card_fin]
    have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    rw [hsq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [maxDegree_bot_eq_zero, hceil]
  decide

end Witnesses

end Papers.arxiv_2401_02765
