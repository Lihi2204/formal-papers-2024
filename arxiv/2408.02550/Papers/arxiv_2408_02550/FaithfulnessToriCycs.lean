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

public import Papers.arxiv_2408_02550.PredicatesTorusLift
public import Papers.arxiv_2408_02550.DisjointCIPoly
import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesEdges
import all Papers.arxiv_2408_02550.PredicatesOtori
import all Papers.arxiv_2408_02550.PredicatesTorusDefs

/-!
# Faithfulness Addenda I: Torus $\mathcal{D}_{21}$, Small-Grid, and $\mathrm{Cycs}$ Equivalences

Formalizes the Case-1 counterexamples, sharp repairs, and full bidirectional equivalence for
$\mathrm{Cycs}$ from Sections 4.1 and 4.6 of Michał Makowski's *On the Complexity of the
Conditional Independence Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`):

1. **Section 4.6 (`\\mathcal{D}_{21}`, line 1054)**: literal `inD21Literal`,
   `predTtori'BodyLiteral`, `predTtori'Literal`, counterexample `twoTileAlternatingSystem`
   (`¬ predTtori'Literal twoTileAlternatingSystem 2 2` vs. `predTtori'_twoTileAlternatingSystem`).
2. **Section 4.6 (`m = 1` / `n = 1`, line 1072)**: counterexample `oneTileUnivSystem`
   (`1 × 1` periodic tiling exists, `¬ predTtori' oneTileUnivSystem 1 1`) and sharp equivalence
   `predTtori'_iff_full_of_ge_two` for `2 ≤ m` and `2 ≤ n`.
3. **Section 4.1 (`CYCS`, line 501)**: `IsTwoRegularBipartiteSupport`,
   `cycs_nonuniform_edge_counterexample`, `lemma_cycs_if`, `lemma_cycs_iff`.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

private lemma fin_two_cases_addenda (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private structure ColdBasis {Ω β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X : Ω → γ) (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV)
    (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) (φF : αF → Fin 2)
    (φW : Fin (k + 1) → αW → Fin 2) (φV : Fin (k + 1) → αV → Fin 2)
    (φVb : Fin (k + 1) → αVb → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2) : Prop where
  hBc : supportCardRV p B = 2
  hCold : predCold p B X W V Vb F
  iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂
  iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
    ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂
  iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
    ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂
  hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2)
  hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
    φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧ φVb i (Vb ω i) = φW i (W ω i) * φF (F ω)
  hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)

/-! ### Part 1: Case-1 Counterexample & Repair for $\mathcal{D}_{21}$ (`Section 4.6`, line 1054) -/

section D21Erratum

/-- Literal printed membership in $\mathcal{D}_{21}$ (`Section 4.6`, line 1054):
`{(4u+2, 4u+1, 4v, 4v+3) : (u, v) ∈ H}`. -/
def inD21Literal (D : TilingSystem) (S : Finset (Fin (4 * D.numTiles))) : Bool :=
  decide (∃ u v : Fin D.numTiles,
    D.horiz u v = true ∧ S = {gTile u 2, gTile u 1, gTile v 0, gTile v 3})

/-- Definitional unfolding of `inD21Literal`. -/
lemma inD21Literal_def (D : TilingSystem) (S : Finset (Fin (4 * D.numTiles))) :
    inD21Literal D S = decide (∃ u v : Fin D.numTiles,
      D.horiz u v = true ∧ S = {gTile u 2, gTile u 1, gTile v 0, gTile v 3}) := by
  unfold inD21Literal; rfl

/-- Quad characterization of literal $\mathcal{D}_{21}$ on `{gTile t₀ 0, ..., gTile t₃ 3}`. -/
def inD21QuadLiteral (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) : Bool :=
  decide (t₁ = t₂ ∧ t₀ = t₃ ∧ D.horiz t₁ t₀ = true)

/-- Definitional unfolding of `inD21QuadLiteral`. -/
lemma inD21QuadLiteral_def (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD21QuadLiteral D t₀ t₁ t₂ t₃ = decide (t₁ = t₂ ∧ t₀ = t₃ ∧ D.horiz t₁ t₀ = true) := by
  unfold inD21QuadLiteral; rfl

private lemma gTile_mem_quad_eq_addenda {N : ℕ} (t₀ t₁ t₂ t₃ x : Fin N) (g : Fin 4)
    (hx : gTile x g ∈ ({gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} : Finset (Fin (4 * N)))) :
    x = match g with | 0 => t₀ | 1 => t₁ | 2 => t₂ | 3 => t₃ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with heq | heq | heq | heq <;>
    · have hv := congrArg (fun a : Fin (4 * N) ↦ a.1) heq
      have hm4 := congrArg (· % 4) hv; simp only [gTile_mod] at hm4
      have hd4 := congrArg (· / 4) hv; simp only [gTile_div] at hd4
      fin_cases g <;> simp at hm4; exact Fin.ext hd4

/-- Equivalence between `inD21QuadLiteral` and `inD21Literal` on tile-corner quadruples. -/
lemma inD21QuadLiteral_iff_inD21Literal (D : TilingSystem) (t₀ t₁ t₂ t₃ : Fin D.numTiles) :
    inD21QuadLiteral D t₀ t₁ t₂ t₃ = true ↔
      inD21Literal D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true := by
  unfold inD21QuadLiteral inD21Literal; rw [decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl, hh⟩
    exact ⟨t₁, t₀, hh, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · rintro ⟨u, v, hh, hs⟩
    have e2 := gTile_mem_quad_eq_addenda t₀ t₁ t₂ t₃ u 2 (by rw [hs]; simp)
    have e1 := gTile_mem_quad_eq_addenda t₀ t₁ t₂ t₃ u 1 (by rw [hs]; simp)
    have e0 := gTile_mem_quad_eq_addenda t₀ t₁ t₂ t₃ v 0 (by rw [hs]; simp)
    have e3 := gTile_mem_quad_eq_addenda t₀ t₁ t₂ t₃ v 3 (by rw [hs]; simp)
    dsimp only at e0 e1 e2 e3
    exact ⟨e1.symm.trans e2, e0.symm.trans e3, by rw [← e1, ← e0]; exact hh⟩

/-- Unquantified body of literal $\mathrm{Ttori}'_{\mathcal{D}}$ using `inD21Literal`
(`Section 4.6`, line 1054). -/
def predTtori'BodyLiteral {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω] [Fintype α₁]
    [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] (D : TilingSystem) (p : PMF Ω) (B : Ω → β)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (4 * D.numTiles + 1) → αW) (V : Ω → Fin (4 * D.numTiles + 1) → αV)
    (Vb : Ω → Fin (4 * D.numTiles + 1) → αVb) (F : Ω → αF) : Prop :=
  predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD11Quad D t₀ t₁ t₂ t₃ = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F) ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD12Quad D t₀ t₁ t₂ t₃ = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
  (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles,
    !inD21Literal D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true →
    let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
    predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
    predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F)

/-- Definitional unfolding of `predTtori'BodyLiteral`. -/
lemma predTtori'BodyLiteral_def {Ω α₁ α₂ γ₁ γ₂ αZ β αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype α₁] [Fintype α₂] [Fintype γ₁] [Fintype γ₂] [Fintype αZ] [Fintype β]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] (D : TilingSystem) (p : PMF Ω)
    (B : Ω → β) (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y₁ : Ω → γ₁) (Y₂ : Ω → γ₂) (Z : Ω → αZ)
    (W : Ω → Fin (4 * D.numTiles + 1) → αW) (V : Ω → Fin (4 * D.numTiles + 1) → αV)
    (Vb : Ω → Fin (4 * D.numTiles + 1) → αVb) (F : Ω → αF) :
    predTtori'BodyLiteral D p B X₁ X₂ Y₁ Y₂ Z W V Vb F =
      (predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD11Quad D t₀ t₁ t₂ t₃ = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F) ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inD12Quad D t₀ t₁ t₂ t₃ = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₁ ω, Y₂ ω, Z ω)) V Vb F) ∧
      (∀ t₀ t₁ t₂ t₃ : Fin D.numTiles,
        !inD21Literal D {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} = true →
        let S := compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)
        predSatLeThreeQuarters p B ∅ S (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
        predSatLeThreeQuarters p B S ∅ (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F)) := by
  unfold predTtori'BodyLiteral; rfl

/-- Full existential literal $\mathrm{Ttori}'_{\mathcal{D}}$ bounded by `m × n`
(`Section 4.6`, line 1054). -/
def predTtori'Literal (D : TilingSystem) (m n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω)
    (B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω))
    (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin (Fintype.card Ω)),
    supportCardRV p B = 2 ∧ supportCardRV p X₁ ≤ m ∧ supportCardRV p X₂ ≤ m ∧
    supportCardRV p Y₁ ≤ n ∧ supportCardRV p Y₂ ≤ n ∧ supportCardRV p Z ≤ 2 ∧
    (∀ i, supportCardRV p (fun ω ↦ W ω i) ≤ 2 ∧
      supportCardRV p (fun ω ↦ V ω i) ≤ 2 ∧ supportCardRV p (fun ω ↦ Vb ω i) ≤ 2) ∧
    supportCardRV p F ≤ 2 ∧ predTtori'BodyLiteral D p B X₁ X₂ Y₁ Y₂ Z W V Vb F

/-- Definitional unfolding of `predTtori'Literal`. -/
lemma predTtori'Literal_def (D : TilingSystem) (m n : ℕ) :
    predTtori'Literal D m n =
      (∃ (Ω : Type) (_ : Fintype Ω) (p : PMF Ω)
        (B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω))
        (W V Vb : Ω → Fin (4 * D.numTiles + 1) → Fin (Fintype.card Ω)),
        supportCardRV p B = 2 ∧ supportCardRV p X₁ ≤ m ∧ supportCardRV p X₂ ≤ m ∧
        supportCardRV p Y₁ ≤ n ∧ supportCardRV p Y₂ ≤ n ∧ supportCardRV p Z ≤ 2 ∧
        (∀ i, supportCardRV p (fun ω ↦ W ω i) ≤ 2 ∧
          supportCardRV p (fun ω ↦ V ω i) ≤ 2 ∧ supportCardRV p (fun ω ↦ Vb ω i) ≤ 2) ∧
        supportCardRV p F ≤ 2 ∧ predTtori'BodyLiteral D p B X₁ X₂ Y₁ Y₂ Z W V Vb F) := by
  unfold predTtori'Literal; rfl

/-- Two-tile counterexample system: horizontal neighbors differ, vertical neighbors agree. -/
@[expose] def twoTileAlternatingSystem : TilingSystem where
  numTiles := 2
  horiz a b := decide (a ≠ b)
  vert a b := decide (a = b)

/-- `twoTileAlternatingSystem` admits a `2 × 2` periodic tiling. -/
theorem twoTileAlternatingSystem_has_periodic_tiling :
    ∃ grid : Fin 2 → Fin 2 → Fin twoTileAlternatingSystem.numTiles,
      IsPeriodicTiling twoTileAlternatingSystem grid := by
  refine ⟨fun i _ ↦ ⟨i.1, i.2⟩, ?_⟩
  rw [isPeriodicTiling_def, isValidTiling_def]
  exact ⟨⟨(fun _ _ _ ↦ by simp [twoTileAlternatingSystem, Fin.ext_iff]),
    (fun _ _ _ ↦ by simp [twoTileAlternatingSystem])⟩,
    (fun _ _ ↦ by simp [twoTileAlternatingSystem]),
    (fun _ _ ↦ by simp [twoTileAlternatingSystem])⟩

/-- Under the repaired `inD21`, `predTtori' twoTileAlternatingSystem 2 2` is satisfied. -/
theorem predTtori'_twoTileAlternatingSystem : predTtori' twoTileAlternatingSystem 2 2 :=
  let ⟨grid, hper⟩ := twoTileAlternatingSystem_has_periodic_tiling
  predTtori'_sat ⟨2, 2, le_rfl, le_rfl, le_rfl, le_rfl, grid, hper⟩

private lemma face_quad_of_sat_addenda {Ω γ αE β αW αV αVb αF : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq γ] [Fintype αE] [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    {D : TilingSystem} {p : PMF Ω} {B : Ω → β} {T : Ω → γ}
    {W : Ω → Fin (4 * D.numTiles + 1) → αW} {V : Ω → Fin (4 * D.numTiles + 1) → αV}
    {Vb : Ω → Fin (4 * D.numTiles + 1) → αVb} {F : Ω → αF} {φF : αF → Fin 2}
    {φW : Fin (4 * D.numTiles + 1) → αW → Fin 2} {φV : Fin (4 * D.numTiles + 1) → αV → Fin 2}
    {φVb : Fin (4 * D.numTiles + 1) → αVb → Fin 2} {wFun : γ → Fin (4 * D.numTiles + 1) → Fin 2}
    (ctx : ColdBasis p B T W V Vb F φF φW φV φVb wFun) {signFun : γ → Fin 2}
    {lblFun : γ → Fin (4 * D.numTiles)}
    (hW_repr : ∀ t ∈ (p.map T).support, wFun t = labelBitVec (signFun t) (lblFun t))
    {E : Ω → αE} (f : γ → αE) (hf : E = f ∘ T)
    {inDQuad : Fin D.numTiles → Fin D.numTiles → Fin D.numTiles → Fin D.numTiles → Bool}
    (hI : ∀ t₀ t₁ t₂ t₃ : Fin D.numTiles, !inDQuad t₀ t₁ t₂ t₃ = true → predSatLeThreeQuarters p B
      ∅ (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) E V Vb F)
    (c₀₀ c₀₁ c₁₀ c₁₁ : γ) (hc1 : p.map T c₀₀ ≠ 0) (hc2 : p.map T c₀₁ ≠ 0)
    (hc3 : p.map T c₁₀ ≠ 0) (hc4 : p.map T c₁₁ ≠ 0) (hs0 : signFun c₀₀ = 0)
    (hs1 : signFun c₀₁ = 0) (hs2 : signFun c₁₀ = 0) (hs3 : signFun c₁₁ = 0)
    (hfe1 : f c₀₁ = f c₀₀) (hfe2 : f c₁₀ = f c₀₀) (hfe3 : f c₁₁ = f c₀₀)
    (hdist : c₀₀ ≠ c₀₁ ∧ c₀₀ ≠ c₁₀ ∧ c₀₀ ≠ c₁₁ ∧ c₀₁ ≠ c₁₀ ∧ c₀₁ ≠ c₁₁ ∧ c₁₀ ≠ c₁₁)
    (hv0 : isVertGroupPair ((lblFun c₀₀).1 % 4) ((lblFun c₀₁).1 % 4) = true)
    (hv1 : isVertGroupPair ((lblFun c₁₀).1 % 4) ((lblFun c₁₁).1 % 4) = true)
    (hh0 : isHorizGroupPair ((lblFun c₀₀).1 % 4) ((lblFun c₁₀).1 % 4) = true)
    (hh1 : isHorizGroupPair ((lblFun c₀₁).1 % 4) ((lblFun c₁₁).1 % 4) = true)
    (hSplit : SplitsUniformly p T E 4) :
    ∃ t₀ t₁ t₂ t₃ : Fin D.numTiles, inDQuad t₀ t₁ t₂ t₃ = true ∧
      ∀ c ∈ ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset γ),
        ((lblFun c).1 % 4 = 0 → (lblFun c).1 / 4 = t₀.1) ∧
        ((lblFun c).1 % 4 = 1 → (lblFun c).1 / 4 = t₁.1) ∧
        ((lblFun c).1 % 4 = 2 → (lblFun c).1 / 4 = t₂.1) ∧
        ((lblFun c).1 % 4 = 3 → (lblFun c).1 / 4 = t₃.1) := by
  classical
  have hgdist := cycle4_groups_all_distinct hv1 hh0 hh1
  have ⟨_, _⟩ := vert_pair_lt_four hv0; have ⟨_, _⟩ := vert_pair_lt_four hv1
  let C : Finset γ := {c₀₀, c₀₁, c₁₀, c₁₁}
  have hinj : ∀ a ∈ C, ∀ b ∈ C, (lblFun a).1 % 4 = (lblFun b).1 % 4 → a = b := fun a ha b hb h ↦ by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases hgdist with ⟨g1, g2, g3, g4, g5, g6⟩
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | rfl | omega
  have hC4 : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1, hdist.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hdist.2.2.2.1, hdist.2.2.2.2.1]),
      Finset.card_pair hdist.2.2.2.2.2]
  have hSeq : C.image (fun c ↦ (lblFun c).1 % 4) = Finset.range 4 :=
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rcases Finset.mem_image.1 hx with ⟨c, hc, rfl⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simpa [Finset.mem_range])
      (by rw [Finset.card_range, Finset.card_image_of_injOn (fun a ha b hb ↦ hinj a ha b hb), hC4])
  have hcov : ∀ r < 4, ∃ c ∈ C, (lblFun c).1 % 4 = r := fun r hr ↦
    Finset.mem_image.1 (hSeq ▸ Finset.mem_range.2 hr)
  obtain ⟨d₀, hd0m, hd0⟩ := hcov 0 (by decide); obtain ⟨d₁, hd1m, hd1⟩ := hcov 1 (by decide)
  obtain ⟨d₂, hd2m, hd2⟩ := hcov 2 (by decide); obtain ⟨d₃, hd3m, hd3⟩ := hcov 3 (by decide)
  let t₀ : Fin D.numTiles := ⟨(lblFun d₀).1 / 4, by omega⟩
  let t₁ : Fin D.numTiles := ⟨(lblFun d₁).1 / 4, by omega⟩
  let t₂ : Fin D.numTiles := ⟨(lblFun d₂).1 / 4, by omega⟩
  let t₃ : Fin D.numTiles := ⟨(lblFun d₃).1 / 4, by omega⟩
  have hmatch : ∀ c ∈ C,
      ((lblFun c).1 % 4 = 0 → (lblFun c).1 / 4 = t₀.1) ∧
      ((lblFun c).1 % 4 = 1 → (lblFun c).1 / 4 = t₁.1) ∧
      ((lblFun c).1 % 4 = 2 → (lblFun c).1 / 4 = t₂.1) ∧
      ((lblFun c).1 % 4 = 3 → (lblFun c).1 / 4 = t₃.1) := fun c hc ↦
    ⟨fun h ↦ by rw [hinj c hc d₀ hd0m (h.trans hd0.symm)],
     fun h ↦ by rw [hinj c hc d₁ hd1m (h.trans hd1.symm)],
     fun h ↦ by rw [hinj c hc d₂ hd2m (h.trans hd2.symm)],
     fun h ↦ by rw [hinj c hc d₃ hd3m (h.trans hd3.symm)]⟩
  have hl_match : ∀ c ∈ C, lblFun c = gTile t₀ 0 ∨ lblFun c = gTile t₁ 1 ∨
      lblFun c = gTile t₂ 2 ∨ lblFun c = gTile t₃ 3 := fun c hc ↦ by
    have hm := hmatch c hc; have h4 : (lblFun c).1 % 4 < 4 := Nat.mod_lt _ (by decide)
    have hdm := Nat.div_add_mod (lblFun c).1 4
    rcases (show (lblFun c).1 % 4 = 0 ∨ (lblFun c).1 % 4 = 1 ∨
        (lblFun c).1 % 4 = 2 ∨ (lblFun c).1 % 4 = 3 by omega) with h | h | h | h
    · left; refine Fin.ext ?_; rw [gTile_def, ← hm.1 h]; have hz : (0 : Fin 4).1 = 0 := rfl; omega
    · right; left; refine Fin.ext ?_; rw [gTile_def, ← hm.2.1 h]
      have hz : (1 : Fin 4).1 = 1 := rfl; omega
    · right; right; left; refine Fin.ext ?_; rw [gTile_def, ← hm.2.2.1 h]
      have hz : (2 : Fin 4).1 = 2 := rfl; omega
    · right; right; right; refine Fin.ext ?_; rw [gTile_def, ← hm.2.2.2 h]
      have hz : (3 : Fin 4).1 = 3 := rfl; omega
  have hgood : inDQuad t₀ t₁ t₂ t₃ = true := by
    by_contra hbad
    have hsat3 := lemma_cold3_only_if_with ctx.hBc ctx.hCold ctx.iF ctx.iV ctx.iVb ctx.hF_law
      ctx.hrel wFun ctx.hW_fun hSplit (hI t₀ t₁ t₂ t₃ (by simp [Bool.eq_false_iff.2 hbad]))
    obtain ⟨ω₀, hω₀, hωt₀⟩ :=
      (PMF.mem_support_map_iff T p c₀₀).1 (((p.map T).mem_support_iff _).2 hc1)
    have hle3 := hsat3 (f c₀₀) ((PMF.mem_support_map_iff E p _).2
      ⟨ω₀, hω₀, by rw [hf, Function.comp_apply, hωt₀]⟩)
    rw [satCount_eq_card_filter p T E wFun _ _ _ inferInstance] at hle3
    have hsub : C ⊆ Finset.univ.filter fun x : γ ↦ p.map (fun ω ↦ (T ω, E ω)) (x, f c₀₀) ≠ 0 ∧
        satIndicator (wFun x) ∅ (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) =
          true := fun c hc ↦ by
      have ⟨hcnz, hcs, hcf⟩ : p.map T c ≠ 0 ∧ signFun c = 0 ∧ f c = f c₀₀ := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨hc1, hs0, rfl⟩
        · exact ⟨hc2, hs1, hfe1⟩
        · exact ⟨hc3, hs2, hfe2⟩
        · exact ⟨hc4, hs3, hfe3⟩
      obtain ⟨ω, hω, hωt⟩ :=
        (PMF.mem_support_map_iff T p c).1 (((p.map T).mem_support_iff _).2 hcnz)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ((p.map _).mem_support_iff _).1
        ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, Prod.ext hωt (by rw [hf, Function.comp_apply,
          hωt, hcf])⟩), ?_⟩
      rw [hW_repr c ((p.map T).mem_support_iff _ |>.2 hcnz), satIndicator_compl4_pos_iff]
      exact ⟨hcs, hl_match c hc⟩
    have h4 := hC4.symm.trans_le ((Finset.card_le_card hsub).trans hle3); omega
  exact ⟨t₀, t₁, t₂, t₃, hgood, hmatch⟩

private lemma d21_literal_body_absurd {Ω : Type} [Fintype Ω] {p : PMF Ω}
    {B X₁ X₂ Y₁ Y₂ Z F : Ω → Fin (Fintype.card Ω)}
    {W V Vb : Ω → Fin (4 * twoTileAlternatingSystem.numTiles + 1) → Fin (Fintype.card Ω)}
    (hBc : supportCardRV p B = 2) (hOt : predOtori' p B X₁ X₂ Y₁ Y₂ Z W V Vb F)
    (hI11 : ∀ t₀ t₁ t₂ t₃ : Fin twoTileAlternatingSystem.numTiles,
      !inD11Quad twoTileAlternatingSystem t₀ t₁ t₂ t₃ = true →
      predSatLeThreeQuarters p B ∅ (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3))
        (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F ∧
      predSatLeThreeQuarters p B (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) ∅
        (fun ω ↦ (X₁ ω, Y₁ ω, Z ω)) V Vb F)
    (hI21 : ∀ t₀ t₁ t₂ t₃ : Fin twoTileAlternatingSystem.numTiles,
      !inD21Literal twoTileAlternatingSystem {gTile t₀ 0, gTile t₁ 1, gTile t₂ 2, gTile t₃ 3} =
        true →
      predSatLeThreeQuarters p B ∅ (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3))
        (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F ∧
      predSatLeThreeQuarters p B (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3)) ∅
        (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F) : False := by
  classical
  have hCt := hOt; rw [predOtori'_def] at hCt; have hCt1 := hCt.1; rw [predCtori'_def] at hCt1
  have hCold := hCt1.2; have hCold' := hCold; rw [predCold_def] at hCold'
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel, _⟩ :=
    predCol'_sound hBc hCold'.1
  obtain ⟨gW, hgW⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W _).1 hCold'.2.1
  let wFun := fun x i ↦ φW i (gW x i)
  have hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω) :=
    fun ω hω ↦ funext fun i ↦ congrArg (φW i) (congrFun (hgW ω hω) i)
  let ctx : ColdBasis p B (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) W V Vb F φF φW φV φVb wFun :=
    ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩
  obtain ⟨signFun, lblFun, z₀, z₁, fwdX₂, bwdX₂, fwdX₁, bwdX₁, fwdY₂, bwdY₂, _, _, _, hzsupp,
    _, _, _, _, hX1p, hX2p, hY1p, _, hTsupp_iff, hW_repr, hEdgeProps⟩ :=
    predOtori'_sound_with hBc hOt iF iW iV iVb hF_law hMI_WF hrel wFun hW_fun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSF11, _, hSF21⟩ :=
    predTori'_sound hBc hCt1.1
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  obtain ⟨x₁₀, hx1₀⟩ : ∃ x, p.map X₁ x ≠ 0 :=
    ⟨X₁ ω₀, ((p.map X₁).mem_support_iff _).1 ((PMF.mem_support_map_iff X₁ p _).2 ⟨ω₀, hω₀, rfl⟩)⟩
  obtain ⟨y₁₀, hy1₀⟩ : ∃ y, p.map Y₁ y ≠ 0 :=
    ⟨Y₁ ω₀, ((p.map Y₁).mem_support_iff _).1 ((PMF.mem_support_map_iff Y₁ p _).2 ⟨ω₀, hω₀, rfl⟩)⟩
  have htz0 := (hTsupp_iff x₁₀ (fwdX₂ x₁₀) y₁₀ (fwdY₂ y₁₀) z₀).2
    ⟨hx1₀, Or.inl rfl, hy1₀, Or.inl rfl, (hzsupp z₀).2 (Or.inl rfl)⟩
  have htz1 := (hTsupp_iff x₁₀ (fwdX₂ x₁₀) y₁₀ (fwdY₂ y₁₀) z₁).2
    ⟨hx1₀, Or.inl rfl, hy1₀, Or.inl rfl, (hzsupp z₁).2 (Or.inr rfl)⟩
  obtain ⟨zs, ht_start, hs_11⟩ : ∃ zs,
      p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω)) (x₁₀, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs) ≠ 0 ∧
      signFun (x₁₀, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs) = 0 := by
    rcases fin_two_cases_addenda (signFun (x₁₀, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, z₀)) with h0 | h1
    · exact ⟨z₀, htz0, h0⟩
    · rcases fin_two_cases_addenda (signFun (x₁₀, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, z₁)) with h0' | h1'
      · exact ⟨z₁, htz1, h0'⟩
      · exact absurd (h1.trans h1'.symm) (hEdgeProps _ _ _ _ _ htz0).2.2.2.2.1
  have hznz := ((hTsupp_iff _ _ _ _ _).1 ht_start).2.2.2.2
  let x₁₁ := fwdX₁ (fwdX₂ x₁₀)
  have hx1₁ : p.map X₁ x₁₁ ≠ 0 := (hX2p (fwdX₂ x₁₀) (hX1p x₁₀ hx1₀).1).2.1
  have hx1_ne : x₁₁ ≠ x₁₀ :=
    ne_of_ne_of_eq (hX2p (fwdX₂ x₁₀) (hX1p x₁₀ hx1₀).1).2.2.1 (hX1p x₁₀ hx1₀).2.2.2.1
  have hbwd_x1₁ : bwdX₂ x₁₁ = fwdX₂ x₁₀ := (hX2p (fwdX₂ x₁₀) (hX1p x₁₀ hx1₀).1).2.2.2.2
  have hbwd_eq : bwdX₁ (fwdX₂ x₁₀) = x₁₀ := (hX1p x₁₀ hx1₀).2.2.2.1
  have hv00 := (hTsupp_iff x₁₀ (bwdX₂ x₁₀) y₁₀ (bwdY₂ y₁₀) zs).2
    ⟨hx1₀, Or.inr rfl, hy1₀, Or.inr rfl, hznz⟩
  have hv01 := (hTsupp_iff x₁₀ (bwdX₂ x₁₀) y₁₀ (fwdY₂ y₁₀) zs).2
    ⟨hx1₀, Or.inr rfl, hy1₀, Or.inl rfl, hznz⟩
  have hv10 := (hTsupp_iff x₁₀ (fwdX₂ x₁₀) y₁₀ (bwdY₂ y₁₀) zs).2
    ⟨hx1₀, Or.inl rfl, hy1₀, Or.inr rfl, hznz⟩
  have hw00 := (hTsupp_iff x₁₁ (bwdX₂ x₁₁) y₁₀ (bwdY₂ y₁₀) zs).2
    ⟨hx1₁, Or.inr rfl, hy1₀, Or.inr rfl, hznz⟩
  have hw01 := (hTsupp_iff x₁₁ (bwdX₂ x₁₁) y₁₀ (fwdY₂ y₁₀) zs).2
    ⟨hx1₁, Or.inr rfl, hy1₀, Or.inl rfl, hznz⟩
  have hs01 : signFun (x₁₀, bwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs) = 0 :=
    (hEdgeProps _ _ _ _ _ ht_start).2.2.1.symm.trans hs_11
  have hs10 : signFun (x₁₀, fwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, zs) = 0 :=
    (hEdgeProps _ _ _ _ _ ht_start).1.symm.trans hs_11
  have hs00 : signFun (x₁₀, bwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, zs) = 0 :=
    (hEdgeProps _ _ _ _ _ hv01).1.symm.trans hs01
  have hw00' : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω))
      (x₁₁, fwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, zs) ≠ 0 := by rwa [← hbwd_x1₁]
  have hw01' : p.map (fun ω ↦ (X₁ ω, X₂ ω, Y₁ ω, Y₂ ω, Z ω))
      (x₁₁, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs) ≠ 0 := by rwa [← hbwd_x1₁]
  have hsw0 : signFun (x₁₁, bwdX₂ x₁₁, y₁₀, bwdY₂ y₁₀, zs) = 0 := by
    have h := (hEdgeProps _ _ _ _ _ hw00').2.2.2.1
    rw [hbwd_eq] at h; rw [hbwd_x1₁]; exact h.trans hs10
  have hsw1 : signFun (x₁₁, bwdX₂ x₁₁, y₁₀, fwdY₂ y₁₀, zs) = 0 := by
    rw [(hEdgeProps _ _ _ _ _ hw00).1]; exact hsw0
  have hXne0 := (hX1p x₁₀ hx1₀).2.2.1; have hYne := (hY1p y₁₀ hy1₀).2.2.1
  have hvc : ∀ a b : ℕ, isVertGroupPair a b = true → isVertGroupPair b a = true := by
    intro a b h; simp only [isVertGroupPair_def, decide_eq_true_eq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hhc : ∀ a b : ℕ, isHorizGroupPair a b = true → isHorizGroupPair b a = true := by
    intro a b h; simp only [isHorizGroupPair_def, decide_eq_true_eq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hI21Q : ∀ t₀ t₁ t₂ t₃ : Fin twoTileAlternatingSystem.numTiles,
      !inD21QuadLiteral twoTileAlternatingSystem t₀ t₁ t₂ t₃ = true →
      predSatLeThreeQuarters p B ∅ (compl4 (gTile t₀ 0) (gTile t₁ 1) (gTile t₂ 2) (gTile t₃ 3))
        (fun ω ↦ (X₂ ω, Y₁ ω, Z ω)) V Vb F := fun t₀ t₁ t₂ t₃ ht ↦ (hI21 t₀ t₁ t₂ t₃ (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at ht ⊢
    exact fun htr ↦ ht ((inD21QuadLiteral_iff_inD21Literal _ _ _ _ _).2 htr))).1
  set v00 := (x₁₀, bwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, zs); set v01 := (x₁₀, bwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs)
  set v10 := (x₁₀, fwdX₂ x₁₀, y₁₀, bwdY₂ y₁₀, zs); set v11 := (x₁₀, fwdX₂ x₁₀, y₁₀, fwdY₂ y₁₀, zs)
  set w00 := (x₁₁, bwdX₂ x₁₁, y₁₀, bwdY₂ y₁₀, zs); set w01 := (x₁₁, bwdX₂ x₁₁, y₁₀, fwdY₂ y₁₀, zs)
  obtain ⟨s₀, _, _, _, hs11_q, hmatchL⟩ := face_quad_of_sat_addenda ctx hW_repr
    (fun t ↦ (t.1, t.2.2.1, t.2.2.2.2)) rfl (fun a b c d h ↦ (hI11 a b c d h).1)
    v00 v01 v10 v11 hv00 hv01 hv10 ht_start hs00 hs01 hs10 hs_11 rfl rfl rfl
    ⟨fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm,
     fun h ↦ hXne0 (congrArg (fun t ↦ t.2.1) h).symm,
     fun h ↦ hXne0 (congrArg (fun t ↦ t.2.1) h).symm,
     fun h ↦ hXne0 (congrArg (fun t ↦ t.2.1) h).symm,
     fun h ↦ hXne0 (congrArg (fun t ↦ t.2.1) h).symm,
     fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm⟩
    (hvc _ _ (hEdgeProps _ _ _ _ _ hv00).2.2.2.2.2.1)
    (hvc _ _ (hEdgeProps _ _ _ _ _ hv10).2.2.2.2.2.1)
    (hhc _ _ (hEdgeProps _ _ _ _ _ hv00).2.2.2.2.2.2.2.1)
    (hhc _ _ (hEdgeProps _ _ _ _ _ hv01).2.2.2.2.2.2.2.1) hSF11
  rw [inD11Quad_def, decide_eq_true_eq] at hs11_q; obtain ⟨rfl, rfl, rfl⟩ := hs11_q
  obtain ⟨t₀, t₁, _, _, ht21, hmatch21⟩ := face_quad_of_sat_addenda ctx hW_repr
    (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2.2)) rfl hI21Q v10 v11 w00 w01 hv10 ht_start hw00 hw01
    hs10 hs_11 hsw0 hsw1 rfl (by dsimp only [w00, v10]; rw [hbwd_x1₁])
    (by dsimp only [w01, v10]; rw [hbwd_x1₁])
    ⟨fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm,
     fun h ↦ hx1_ne (congrArg Prod.fst h).symm, fun h ↦ hx1_ne (congrArg Prod.fst h).symm,
     fun h ↦ hx1_ne (congrArg Prod.fst h).symm, fun h ↦ hx1_ne (congrArg Prod.fst h).symm,
     fun h ↦ hYne (congrArg (fun t ↦ t.2.2.2.1) h).symm⟩
    (hvc _ _ (hEdgeProps _ _ _ _ _ hv10).2.2.2.2.2.1)
    (hvc _ _ (hEdgeProps _ _ _ _ _ hw00).2.2.2.2.2.1)
    (by have h := (hEdgeProps _ _ _ _ _ hw00').2.2.2.2.2.2.2.2
        rw [hbwd_eq] at h; exact hhc _ _ (by dsimp only [w00]; rwa [hbwd_x1₁]))
    (by have h := (hEdgeProps _ _ _ _ _ hw01').2.2.2.2.2.2.2.2
        rw [hbwd_eq] at h; exact hhc _ _ (by dsimp only [w01]; rwa [hbwd_x1₁])) hSF21
  rw [inD21QuadLiteral_def, decide_eq_true_eq] at ht21; obtain ⟨rfl, rfl, hhor⟩ := ht21
  have hne_t : t₁.1 ≠ t₀.1 := Fin.val_ne_of_ne (by simpa [twoTileAlternatingSystem] using hhor)
  have hm10 := hmatchL v10 (by simp); have hm11 := hmatchL v11 (by simp)
  have ht10 := hmatch21 v10 (by simp); have ht11 := hmatch21 v11 (by simp)
  have hvp_L1 := hvc _ _ (hEdgeProps _ _ _ _ _ hv10).2.2.2.2.2.1
  rw [isVertGroupPair_def, decide_eq_true_eq] at hvp_L1
  rcases hvp_L1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne_t ((ht11.2.1 h2).symm.trans ((hm11.2.1 h2).trans
      ((hm10.1 h1).symm.trans (ht10.1 h1))))
  · exact hne_t ((ht10.2.1 h1).symm.trans ((hm10.2.1 h1).trans
      ((hm11.1 h2).symm.trans (ht11.1 h2))))
  · exact hne_t ((ht10.2.2.1 h1).symm.trans ((hm10.2.2.1 h1).trans
      ((hm11.2.2.2 h2).symm.trans (ht11.2.2.2 h2))))
  · exact hne_t ((ht11.2.2.1 h2).symm.trans ((hm11.2.2.1 h2).trans
      ((hm10.2.2.2 h1).symm.trans (ht10.2.2.2 h1))))

/-- Under the literal printed $\mathcal{D}_{21}$ (`Section 4.6`, line 1054),
`predTtori'Literal twoTileAlternatingSystem 2 2` is false (standard Lean axioms only). -/
theorem not_predTtori'Literal_twoTileAlternatingSystem :
    ¬ predTtori'Literal twoTileAlternatingSystem 2 2 := by
  intro h; rw [predTtori'Literal_def] at h
  rcases h with ⟨Ω, _, p, B, X₁, X₂, Y₁, Y₂, Z, F, W, V, Vb, hBc, _, _, _, _, _, _, _, hBody⟩
  rw [predTtori'BodyLiteral_def] at hBody
  exact d21_literal_body_absurd hBc hBody.1 hBody.2.1 hBody.2.2.2

end D21Erratum

/-! ### Part 2: Case-1 Counterexample & Repair for `m = 1` / `n = 1` (`Section 4.6`, line 1072) -/

section SmallGridErratum

/-- One-tile universal tiling system (`numTiles = 1`, `horiz = true`, `vert = true`). -/
@[expose] def oneTileUnivSystem : TilingSystem where
  numTiles := 1; horiz _ _ := true; vert _ _ := true

/-- `oneTileUnivSystem` admits a `1 × 1` periodic tiling containing tile `0`. -/
theorem oneTileUnivSystem_mem_periodic :
    ⟨oneTileUnivSystem, ⟨0, Nat.one_pos⟩, 1, 1⟩ ∈ periodicBoundedTilingLang := by
  rw [mem_periodicBoundedTilingLang_iff]
  refine ⟨1, 1, Nat.one_pos, le_rfl, Nat.one_pos, le_rfl, fun _ _ ↦ ⟨0, Nat.one_pos⟩, ?_,
    ⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩, rfl⟩
  rw [isPeriodicTiling_def, isValidTiling_def]
  exact ⟨⟨(fun _ hm _ ↦ absurd hm (by omega)), (fun _ _ hn ↦ absurd hn (by omega))⟩,
    (fun _ _ ↦ rfl), (fun _ _ ↦ rfl)⟩

/-- `predTtori' oneTileUnivSystem 1 1` is false because `predCycs` enforces `2 ≤ card(X₁)`. -/
theorem not_predTtori'_oneTileUnivSystem : ¬ predTtori' oneTileUnivSystem 1 1 := by
  intro h; obtain ⟨K, _, hK2, hKm, _⟩ := predTtori'_only_if h; omega

private lemma mod_succ_step {K : ℕ} (hK : 0 < K) {P : Fin K → Fin K → Prop}
    (h1 : ∀ m (hm : m + 1 < K), P ⟨m, by omega⟩ ⟨m + 1, hm⟩)
    (hw : P ⟨K - 1, by omega⟩ ⟨0, hK⟩) (x : ℕ) :
    P ⟨x % K, Nat.mod_lt _ hK⟩ ⟨(x + 1) % K, Nat.mod_lt _ hK⟩ := by
  by_cases hk1 : K = 1
  · subst hk1; simpa [Fin.ext_iff, Nat.mod_one] using hw
  · by_cases hlt : x % K + 1 < K
    · have hltK : 1 < K := by omega
      have hmod : (x + 1) % K = x % K + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hltK, Nat.mod_eq_of_lt hlt]
      have hfin : (⟨(x + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨x % K + 1, hlt⟩ := Fin.ext hmod
      rw [hfin]; exact h1 (x % K) hlt
    · have hxm : x % K = K - 1 := by have := Nat.mod_lt x hK; omega
      have heq : (x + 1) % K = 0 := by
        rw [Nat.add_mod, hxm, Nat.mod_eq_of_lt (show 1 < K by omega),
          Nat.sub_add_cancel hK, Nat.mod_self]
      rw [show (⟨x % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨K - 1, by omega⟩ from Fin.ext hxm,
        show (⟨(x + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ from Fin.ext heq]
      exact hw

private lemma isPeriodicTiling_tileDouble {D : TilingSystem} {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (grid : Fin K → Fin L → Fin D.numTiles) (hper : IsPeriodicTiling D grid) :
    let K' := if K = 1 then 2 else K; let L' := if L = 1 then 2 else L
    IsPeriodicTiling D (fun (i : Fin K') (j : Fin L') ↦
      grid ⟨i.1 % K, Nat.mod_lt _ hK⟩ ⟨j.1 % L, Nat.mod_lt _ hL⟩) := by
  intro K' L'; rw [isPeriodicTiling_def, isValidTiling_def] at hper ⊢
  have hK'pos : 0 < K' := by dsimp [K']; split_ifs <;> omega
  have hL'pos : 0 < L' := by dsimp [L']; split_ifs <;> omega
  have hKdiv : K ∣ K' := by dsimp [K']; split_ifs with h <;> [exact ⟨2, by rw [h]⟩; exact dvd_rfl]
  have hLdiv : L ∣ L' := by dsimp [L']; split_ifs with h <;> [exact ⟨2, by rw [h]⟩; exact dvd_rfl]
  have hH := fun x y ↦ mod_succ_step hK (P := fun a b ↦ D.horiz (grid a y) (grid b y) = true)
    (fun m hm ↦ hper.1.1 m hm y) (hper.2.1 hK y) x
  have hV := fun x y ↦ mod_succ_step hL (P := fun a b ↦ D.vert (grid x a) (grid x b) = true)
    (fun n hn ↦ hper.1.2 x n hn) (hper.2.2 x hL) y
  refine ⟨⟨fun m _ n ↦ hH m _, fun m n _ ↦ hV _ n⟩, fun _ n ↦ ?_, fun m _ ↦ ?_⟩
  · have hi0 : (⟨0, hK'pos⟩ : Fin K').1 % K = ((K' - 1) + 1) % K := by
      dsimp; rw [Nat.sub_add_cancel hK'pos, Nat.dvd_iff_mod_eq_zero.1 hKdiv]
    simpa [hi0] using hH (K' - 1) ⟨n.1 % L, Nat.mod_lt _ hL⟩
  · have hj0 : (⟨0, hL'pos⟩ : Fin L').1 % L = ((L' - 1) + 1) % L := by
      dsimp; rw [Nat.sub_add_cancel hL'pos, Nat.dvd_iff_mod_eq_zero.1 hLdiv]
    simpa [hj0] using hV ⟨m.1 % K, Nat.mod_lt _ hK⟩ (L' - 1)

/-- Sharp equivalence for `predTtori' D m n` when `2 ≤ m` and `2 ≤ n` (`Section 4.6`, line 1072):
holds iff `D` admits any nonempty periodic tiling of size `K × L` with `K ≤ m` and `L ≤ n`. -/
theorem predTtori'_iff_full_of_ge_two (D : TilingSystem) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    predTtori' D m n ↔ ∃ (K L : ℕ), 0 < K ∧ K ≤ m ∧ 0 < L ∧ L ≤ n ∧
      ∃ grid : Fin K → Fin L → Fin D.numTiles, IsPeriodicTiling D grid := by
  refine ⟨fun h ↦ let ⟨K, L, _, hKm, _, hLn, g, hp⟩ := predTtori'_only_if h
    ⟨K, L, by omega, hKm, by omega, hLn, g, hp⟩, ?_⟩
  rintro ⟨K, L, hK, hKm, hL, hLn, grid, hper⟩
  let K' := if K = 1 then 2 else K; let L' := if L = 1 then 2 else L
  exact predTtori'_sat ⟨K', L', by dsimp [K']; split_ifs <;> omega,
    by dsimp [K']; split_ifs <;> omega, by dsimp [L']; split_ifs <;> omega,
    by dsimp [L']; split_ifs <;> omega,
    fun i j ↦ grid ⟨i.1 % K, Nat.mod_lt _ hK⟩ ⟨j.1 % L, Nat.mod_lt _ hL⟩,
    isPeriodicTiling_tileDouble hK hL grid hper⟩

end SmallGridErratum

/-! ### Part 3: Full `iff` for `CYCS` (`Section 4.1`) and `cold1/2/3` (`Section 4.4`) -/

section CycsEquivalence

/-- Support of `(X₁, X₂)` forms a 2-regular bipartite graph (`Section 4.1`, line 501). -/
def IsTwoRegularBipartiteSupport {Ω α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (p : PMF Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) : Prop :=
  (∀ x₁, p.map X₁ x₁ ≠ 0 → (@Finset.filter α₂ (fun x₂ ↦
    p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0) (Classical.decPred _) Finset.univ).card = 2) ∧
  (∀ x₂, p.map X₂ x₂ ≠ 0 → (@Finset.filter α₁ (fun x₁ ↦
    p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0) (Classical.decPred _) Finset.univ).card = 2)

/-- Definitional unfolding of `IsTwoRegularBipartiteSupport`. -/
lemma isTwoRegularBipartiteSupport_def {Ω α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (p : PMF Ω) (X₁ : Ω → α₁) (X₂ : Ω → α₂) :
    IsTwoRegularBipartiteSupport p X₁ X₂ =
      ((∀ x₁, p.map X₁ x₁ ≠ 0 → (@Finset.filter α₂ (fun x₂ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω))
        (x₁, x₂) ≠ 0) (Classical.decPred _) Finset.univ).card = 2) ∧
      (∀ x₂, p.map X₂ x₂ ≠ 0 → (@Finset.filter α₁ (fun x₁ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω))
        (x₁, x₂) ≠ 0) (Classical.decPred _) Finset.univ).card = 2)) := by
  unfold IsTwoRegularBipartiteSupport; rfl

private lemma unif_ennreal {Ω α : Type*} [Fintype Ω] {p : PMF Ω} {X : Ω → α}
    (hU : IsUniformOnSupport p X) {x : α} (hx : p.map X x ≠ 0) :
    p.map X x = ((supportCardRV p X : ℕ) : ℝ≥0∞)⁻¹ :=
  (ENNReal.toReal_eq_toReal_iff' ((p.map X).apply_ne_top x) (ENNReal.inv_ne_top.2
    (Nat.cast_ne_zero.2 (supportCardRV_pos p X).ne'))).1
    (by simpa [one_div] using isUniformOnSupport_const_value hU hx)

private lemma predCycs_pair_uniform {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂]
    [Fintype β] {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (hCycs : predCycs p B X₁ X₂) :
    IsUniformOnSupport p (fun ω ↦ (X₁ ω, X₂ ω)) := by
  classical
  rcases hCycs with ⟨U, _, hX₁', _, hU', hi1, _, _, hX21U, hU12⟩
  have ⟨hUu, hUc⟩ := predUnifK_sound hBc hU'; have hX1u := isUniformOnSupport_of_predUnif hX₁'
  obtain ⟨g₂, hg₂⟩ := (condEntropyBits_eq_zero_iff_exists_fun _ _ _).1 hX21U
  obtain ⟨gU, hgU⟩ := (condEntropyBits_eq_zero_iff_exists_fun _ _ _).1 hU12
  rw [isUniformOnSupport_def]
  refine ⟨((supportCardRV p X₁ : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹, fun ⟨a, b⟩ he ↦ ?_⟩
  obtain ⟨z₀, hz₀, hz0eq⟩ := (PMF.mem_support_map_iff _ p _).1 (((p.map _).mem_support_iff _).2 he)
  obtain ⟨ha0, hb0⟩ := Prod.mk.inj hz0eq
  have hmeq : p.map (fun ω ↦ (X₁ ω, X₂ ω)) (a, b) = p.map (fun ω ↦ (X₁ ω, U ω)) (a, U z₀) := by
    rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun z ↦ ?_
    by_cases hz0 : p z = 0
    · simp [hz0]
    · have hz : z ∈ p.support := (p.mem_support_iff z).2 hz0
      by_cases hL : (a, b) = (X₁ z, X₂ z)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hL
        simp [(hgU z₀ hz₀).trans (by rw [ha0, hb0, ← hgU z hz])]
      · have hR : (a, U z₀) ≠ (X₁ z, U z) := fun h ↦ hL <| by
          obtain ⟨rfl, hu⟩ := Prod.mk.inj h
          exact Prod.ext rfl (by rw [← hb0, hg₂ z₀ hz₀, ha0, hu, ← hg₂ z hz])
        simp [hL, hR]
  have hX1_nz : p.map X₁ a ≠ 0 :=
    ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨z₀, hz₀, ha0⟩)
  have hU_nz : p.map U (U z₀) ≠ 0 :=
    ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨z₀, hz₀, rfl⟩)
  rw [hmeq, (mutualInfoBits_eq_zero_iff p X₁ U).1 hi1 a (U z₀),
    unif_ennreal hX1u hX1_nz, unif_ennreal hUu hU_nz, hUc]; norm_num

/-- Counterexample showing `IsUniformOnSupport p (X₁, X₂)` is strictly required for `CYCS`:
on `Fin 6`, `X₁, X₂ ~ Unif(2)` have 2-regular bipartite support yet non-uniform edge weights. -/
theorem cycs_nonuniform_edge_counterexample :
    let p : PMF (Fin 6) := PMF.uniformFintype (Fin 6)
    let B : Fin 6 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    let X₁ : Fin 6 → Fin 2 := fun i ↦ if i.1 < 3 then 0 else 1
    let X₂ : Fin 6 → Fin 2 := fun i ↦ if i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 then 1 else 0
    IsUniformOnSupport p X₁ ∧ IsUniformOnSupport p X₂ ∧ IsTwoRegularBipartiteSupport p X₁ X₂ ∧
      ¬ IsUniformOnSupport p (fun ω ↦ (X₁ ω, X₂ ω)) ∧
      ¬ ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
        predCycs (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst)
          (X₁ ∘ Prod.fst) (X₂ ∘ Prod.fst) := by
  intro p B X₁ X₂
  have hp_map : ∀ {α : Type} [DecidableEq α] (f : Fin 6 → α) (y : α),
      p.map f y = ((Finset.univ.filter fun i : Fin 6 ↦ f i = y).card : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ := by
    intro α _ f y; rw [PMF.map_apply, tsum_fintype]
    trans ∑ i : Fin 6, if f i = y then (6 : ℝ≥0∞)⁻¹ else 0
    · exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : y = f i <;> simp [h, eq_comm, p, PMF.uniformFintype_apply]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hPair_nz : ∀ e : Fin 2 × Fin 2, p.map (fun ω ↦ (X₁ ω, X₂ ω)) e ≠ 0 := fun ⟨a, b⟩ ↦ by
    rw [hp_map]; refine mul_ne_zero (Nat.cast_ne_zero.2 ?_) (by simp)
    fin_cases a <;> fin_cases b <;> decide
  have hNotPair : ¬ IsUniformOnSupport p (fun ω ↦ (X₁ ω, X₂ ω)) := by
    rw [isUniformOnSupport_def]; rintro ⟨c, hc⟩
    have h00 := hc (0, 0) (hPair_nz (0, 0)); have h01 := hc (0, 1) (hPair_nz (0, 1))
    rw [hp_map] at h00 h01
    have hto := congrArg ENNReal.toReal (h00.trans h01.symm)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at hto
    have h2 : (Finset.univ.filter fun i : Fin 6 ↦ (X₁ i, X₂ i) = (0, 0)).card = 2 := by decide
    have h1 : (Finset.univ.filter fun i : Fin 6 ↦ (X₁ i, X₂ i) = (0, 1)).card = 1 := by decide
    rw [h2, h1] at hto; norm_num at hto
  have hU : ∀ (f : Fin 6 → Fin 2), (∀ x : Fin 2, (Finset.univ.filter fun i ↦ f i = x).card = 3) →
      IsUniformOnSupport p f := fun f hf ↦ by
    rw [isUniformOnSupport_def]; refine ⟨(2 : ℝ≥0∞)⁻¹, fun x _ ↦ ?_⟩; rw [hp_map, hf x]
    exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)).1
      (by norm_num)
  refine ⟨hU X₁ (fun x ↦ by fin_cases x <;> decide), hU X₂ (fun x ↦ by fin_cases x <;> decide),
    ?_, hNotPair, ?_⟩
  · rw [isTwoRegularBipartiteSupport_def]; refine ⟨fun x₁ _ ↦ ?_, fun x₂ _ ↦ ?_⟩
    · have hfilt : (@Finset.filter (Fin 2) (fun y ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, y) ≠ 0)
          (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hPair_nz (x₁, y)
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    · have hfilt : (@Finset.filter (Fin 2) (fun y ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (y, x₂) ≠ 0)
          (Classical.decPred _) Finset.univ) = Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hPair_nz (y, x₂)
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · classical
    rintro ⟨Aux, _, _, hCycs⟩
    have hfst := prodPMF_map_fst p (PMF.uniformFintype Aux)
    have hBc : supportCardRV (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) = 2 := by
      rw [supportCardRV_comp_map hfst B, supportCardRV_def]
      rw [show (@Finset.image (Fin 6) (Fin 2) (Classical.decEq _) B
          (@Finset.filter (Fin 6) (fun ω ↦ p ω ≠ 0) (Classical.decPred _) Finset.univ)) =
          Finset.univ from by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases y <;> [exact ⟨0, by simp [p, PMF.uniformFintype_apply], rfl⟩;
          exact ⟨1, by simp [p, PMF.uniformFintype_apply], rfl⟩], Finset.card_univ,
            Fintype.card_fin]
    exact hNotPair ((isUniformOnSupport_comp_map hfst (fun ω ↦ (X₁ ω, X₂ ω))).1
      (predCycs_pair_uniform hBc hCycs))

private lemma cycs_marginal_U_law {Ω α β : Type*} [Finite α] [Fintype β] {p : PMF Ω}
    (A : Ω → α) (B : Ω → β) (colAB : α × β → Fin 2) {c : ℝ≥0∞}
    (hc : ∀ a b, p.map (fun ω ↦ (A ω, B ω)) (a, b) ≠ 0 → p.map (fun ω ↦ (A ω, B ω)) (a, b) = c⁻¹)
    (hdeg : ∀ a, p.map A a ≠ 0 →
      (Finset.univ.filter fun b : β ↦ p.map (fun ω ↦ (A ω, B ω)) (a, b) ≠ 0).card = 2)
    (hbij : ∀ a, p.map A a ≠ 0 → ∀ u : Fin 2,
      ∃! b, p.map (fun ω ↦ (A ω, B ω)) (a, b) ≠ 0 ∧ colAB (a, b) = u)
    (a : α) (u : Fin 2) :
    p.map (fun ω ↦ (A ω, colAB (A ω, B ω))) (a, u) = p.map A a * (2 : ℝ≥0∞)⁻¹ := by
  classical
  by_cases ha : p.map A a = 0
  · rw [ha, zero_mul]; by_contra hnz
    obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1 (((p.map _).mem_support_iff _).2 hnz)
    exact ((p.map A).mem_support_iff _).1
      ((PMF.mem_support_map_iff A p _).2 ⟨ω, hω, (Prod.mk.inj hωeq).1⟩) ha
  · obtain ⟨b, ⟨hab_nz, hcol⟩, huniq⟩ := hbij a ha u
    have hmap1 : p.map (fun ω ↦ (A ω, colAB (A ω, B ω))) (a, u) = c⁻¹ := by
      rw [← hc a b hab_nz, PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        have hωnz : p.map (fun ω ↦ (A ω, B ω)) (A ω, B ω) ≠ 0 :=
          ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩)
        by_cases hL : (a, u) = (A ω, colAB (A ω, B ω))
        · obtain ⟨haeq, hueq⟩ := Prod.mk.inj hL
          simp [haeq, huniq (B ω) ⟨haeq ▸ hωnz, by rw [haeq, hueq]⟩, hueq]
        · have hR : (a, b) ≠ (A ω, B ω) := fun h ↦ hL <| by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Prod.ext rfl hcol.symm
          simp [hL, hR]
    have hA_val : p.map A a = (2 : ℝ≥0∞) * c⁻¹ := by
      rw [← pmf_map_proj_sum_left_edges p B A a]
      have hswap : ∑ y : β, p.map (fun ω ↦ (B ω, A ω)) (y, a) =
          ∑ y : β, p.map (fun ω ↦ (A ω, B ω)) (a, y) := Finset.sum_congr rfl fun y _ ↦ by
        rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
        by_cases h : (y, a) = (B ω, A ω)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp
        · have h' : (a, y) ≠ (A ω, B ω) := fun e ↦ h (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
          simp [h, h']
      rw [hswap, ← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun y : β ↦ p.map (fun ω ↦ (A ω, B ω)) (a, y) ≠ 0))
          (fun y _ hy ↦ by simpa [Finset.mem_filter] using hy)]
      rw [Finset.sum_congr rfl fun y hy ↦ hc a y (Finset.mem_filter.1 hy).2,
        Finset.sum_const, nsmul_eq_mul, hdeg a ha]; norm_cast
    rw [hmap1, hA_val, mul_assoc, mul_comm c⁻¹ _, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- "If" direction of Lemma `\label{lemma:cycs}` (`Section 4.1`, line 501): constructs a 2-edge
coloring `U₀` on a 2-regular bipartite support via `SimpleGraph.exists_bipartite_edge_list_coloring`
and lifts it via `predCycs_lift`. -/
theorem lemma_cycs_if {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    {p : PMF Ω} {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    {X₁ : Ω → α₁} {X₂ : Ω → α₂} (hX₁ : IsUniformOnSupport p X₁) (hX₂ : IsUniformOnSupport p X₂)
    (hPair : IsUniformOnSupport p (fun ω ↦ (X₁ ω, X₂ ω)))
    (hReg : IsTwoRegularBipartiteSupport p X₁ X₂) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predCycs (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst)
        (X₁ ∘ Prod.fst) (X₂ ∘ Prod.fst) := by
  classical
  let S : Finset (α₁ × α₂) := Finset.univ.filter fun e ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) e ≠ 0
  have hSe : ∀ {e}, e ∈ S → p.map X₁ e.1 ≠ 0 ∧ p.map X₂ e.2 ≠ 0 := fun {e} he ↦ by
    obtain ⟨ω, hω, hωe⟩ := (PMF.mem_support_map_iff _ p e).1
      (((p.map _).mem_support_iff e).2 (Finset.mem_filter.1 he).2)
    exact ⟨((p.map X₁).mem_support_iff _).1 ((PMF.mem_support_map_iff X₁ p _).2
      ⟨ω, hω, (Prod.mk.inj hωe).1⟩), ((p.map X₂).mem_support_iff _).1
      ((PMF.mem_support_map_iff X₂ p _).2 ⟨ω, hω, (Prod.mk.inj hωe).2⟩)⟩
  have hfib1 : ∀ x₁, p.map X₁ x₁ ≠ 0 → (Digraph.fiber S Prod.fst x₁).card = 2 := fun x₁ hx₁ ↦ by
    have himg : (Digraph.fiber S Prod.fst x₁).image Prod.snd =
        Finset.univ.filter fun x₂ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 := by
      ext x₂; simp only [Finset.mem_image, Digraph.mem_fiber_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨_, ⟨hm, ha⟩, hb⟩ ↦ by subst ha hb; exact hm, fun h ↦ ⟨(x₁, x₂), ⟨h, rfl⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (fun a ha b hb h ↦ Prod.ext
      ((Digraph.mem_fiber_iff.1 ha).2.trans (Digraph.mem_fiber_iff.1 hb).2.symm) h), himg]
    convert hReg.1 x₁ hx₁
  have hfib2 : ∀ x₂, p.map X₂ x₂ ≠ 0 → (Digraph.fiber S Prod.snd x₂).card = 2 := fun x₂ hx₂ ↦ by
    have himg : (Digraph.fiber S Prod.snd x₂).image Prod.fst =
        Finset.univ.filter fun x₁ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 := by
      ext x₁; simp only [Finset.mem_image, Digraph.mem_fiber_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨_, ⟨hm, ha⟩, hb⟩ ↦ by subst ha hb; exact hm, fun h ↦ ⟨(x₁, x₂), ⟨h, rfl⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (fun a ha b hb h ↦ Prod.ext h
      ((Digraph.mem_fiber_iff.1 ha).2.trans (Digraph.mem_fiber_iff.1 hb).2.symm)), himg]
    convert hReg.2 x₂ hx₂
  obtain ⟨col, _, hcol⟩ := SimpleGraph.exists_bipartite_edge_list_coloring S Prod.fst Prod.snd
    (fun _ ↦ (Finset.univ : Finset (Fin 2))) fun e he ↦ by
      rw [hfib1 e.1 (hSe he).1, hfib2 e.2 (hSe he).2]; decide
  let U₀ : Ω → Fin 2 := fun ω ↦ col (X₁ ω, X₂ ω)
  have hS_card : S.card = supportCardRV p (fun ω ↦ (X₁ ω, X₂ ω)) := by
    rw [supportCardRV_def]; congr 1; ext e
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨ω, hω, hωe⟩ ↦ ?_⟩
    · obtain ⟨ω, hω, hωe⟩ := (PMF.mem_support_map_iff _ p e).1 (((p.map _).mem_support_iff e).2 h)
      exact ⟨ω, (p.mem_support_iff ω).1 hω, hωe⟩
    · exact ((p.map _).mem_support_iff e).1
        ((PMF.mem_support_map_iff _ p e).2 ⟨ω, (p.mem_support_iff ω).2 hω, hωe⟩)
  have hPair_val : ∀ x₁ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 →
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) = (S.card : ℝ≥0∞)⁻¹ := fun x₁ x₂ h ↦ by
    rw [unif_ennreal hPair h, hS_card]
  have h1_bij : ∀ x₁, p.map X₁ x₁ ≠ 0 → ∀ u : Fin 2,
      ∃! x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ∧ col (x₁, x₂) = u := fun x₁ hx₁ u ↦ by
    have hinj : Set.InjOn col (Digraph.fiber S Prod.fst x₁) := fun e₁ he₁ e₂ he₂ heq ↦ by
      by_contra hne; exact hcol e₁ (Digraph.mem_fiber_iff.1 he₁).1 e₂
        (Digraph.mem_fiber_iff.1 he₂).1 hne
        (Or.inl ((Digraph.mem_fiber_iff.1 he₁).2.trans (Digraph.mem_fiber_iff.1 he₂).2.symm)) heq
    have himg : (Digraph.fiber S Prod.fst x₁).image col = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn hinj, hfib1 x₁ hx₁, Fintype.card_fin])
    obtain ⟨e, heF, hec⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ u)
    obtain ⟨heS, rfl⟩ := Digraph.mem_fiber_iff.1 heF
    refine ⟨e.2, ⟨(Finset.mem_filter.1 heS).2, hec⟩, fun x₂' ⟨hxS', hc'⟩ ↦ ?_⟩
    by_contra hne; exact hcol (e.1, x₂') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS'⟩) e heS
      (fun h ↦ hne (congrArg Prod.snd h)) (Or.inl rfl) (hc'.trans hec.symm)
  have hswap_nz : ∀ x₁ x₂, p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0 ↔
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 := fun x₁ x₂ ↦ by
    simp only [← (p.map _).mem_support_iff, PMF.mem_support_map_iff, Prod.ext_iff]
    exact ⟨fun ⟨ω, hω, h2, h1⟩ ↦ ⟨ω, hω, h1, h2⟩, fun ⟨ω, hω, h1, h2⟩ ↦ ⟨ω, hω, h2, h1⟩⟩
  have h2_bij : ∀ x₂, p.map X₂ x₂ ≠ 0 → ∀ u : Fin 2,
      ∃! x₁, p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0 ∧ col (x₁, x₂) = u := fun x₂ hx₂ u ↦ by
    have hinj : Set.InjOn col (Digraph.fiber S Prod.snd x₂) := fun e₁ he₁ e₂ he₂ heq ↦ by
      by_contra hne; exact hcol e₁ (Digraph.mem_fiber_iff.1 he₁).1 e₂
        (Digraph.mem_fiber_iff.1 he₂).1 hne
        (Or.inr ((Digraph.mem_fiber_iff.1 he₁).2.trans (Digraph.mem_fiber_iff.1 he₂).2.symm)) heq
    have himg : (Digraph.fiber S Prod.snd x₂).image col = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn hinj, hfib2 x₂ hx₂, Fintype.card_fin])
    obtain ⟨e, heF, hec⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ u)
    obtain ⟨heS, rfl⟩ := Digraph.mem_fiber_iff.1 heF
    refine ⟨e.1, ⟨(hswap_nz e.1 e.2).2 (Finset.mem_filter.1 heS).2, hec⟩, fun x₁' ⟨hxS', hc'⟩ ↦ ?_⟩
    by_contra hne
    exact hcol (x₁', e.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hswap_nz x₁' e.2).1 hxS'⟩)
      e heS (fun h ↦ hne (congrArg Prod.fst h)) (Or.inr rfl) (hc'.trans hec.symm)
  have hX1U_law := cycs_marginal_U_law X₁ X₂ col hPair_val
    (fun x₁ hx₁ ↦ by convert hReg.1 x₁ hx₁) h1_bij
  have hswap_val : ∀ x₂ x₁, p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0 →
      p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) = (S.card : ℝ≥0∞)⁻¹ := fun x₂ x₁ h ↦ by
    have heq : p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) = p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) := by
      rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
      by_cases h1 : (x₂, x₁) = (X₂ ω, X₁ ω)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; simp
      · have h2 : (x₁, x₂) ≠ (X₁ ω, X₂ ω) :=
          fun e ↦ h1 (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
        simp [h1, h2]
    rw [heq]; exact hPair_val x₁ x₂ (by rwa [← heq])
  have hX2_deg : ∀ x₂, p.map X₂ x₂ ≠ 0 →
      (Finset.univ.filter fun x₁ : α₁ ↦ p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0).card = 2 := by
    intro x₂ hx₂
    rw [show (Finset.univ.filter fun x₁ : α₁ ↦ p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0) =
        Finset.univ.filter fun x₁ : α₁ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 from by
      ext x₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswap_nz]]
    convert hReg.2 x₂ hx₂
  have hX2U_law := cycs_marginal_U_law X₂ X₁ (fun e ↦ col (e.2, e.1)) hswap_val hX2_deg h2_bij
  have hU_law : p.map U₀ = PMF.uniformFintype (Fin 2) := by
    ext u; dsimp only [U₀]; rw [(pmf_map_proj_sum_left_edges p X₁ (fun ω ↦ col (X₁ ω,
      X₂ ω)) u).symm]; simp_rw [hX1U_law, ← Finset.sum_mul]
    rw [show ∑ x₁ : α₁, p.map X₁ x₁ = 1 by simpa [tsum_fintype] using (p.map X₁).tsum_coe,
      one_mul, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  have hU₀ : IsUniformOnSupport p U₀ := by
    rw [isUniformOnSupport_def]; refine ⟨(2 : ℝ≥0∞)⁻¹, fun u _ ↦ ?_⟩
    rw [hU_law, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  have hU₀c : supportCardRV p U₀ = 2 := by
    rw [supportCardRV_def]
    rw [show (@Finset.image Ω (Fin 2) (Classical.decEq _) U₀
        (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (Classical.decPred _) Finset.univ)) = Finset.univ from
      by ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
         obtain ⟨ω, hω, hωu⟩ := (PMF.mem_support_map_iff U₀ p u).1
           (((p.map U₀).mem_support_iff u).2 (by rw [hU_law, PMF.uniformFintype_apply]; simp))
         exact ⟨ω, (p.mem_support_iff ω).1 hω, hωu⟩, Finset.card_univ, Fintype.card_fin]
  have hi1 : mutualInfoBits p X₁ U₀ = 0 := (mutualInfoBits_eq_zero_iff p X₁ U₀).2 fun x₁ u ↦ by
    rw [hX1U_law, hU_law, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  have hi2 : mutualInfoBits p X₂ U₀ = 0 := (mutualInfoBits_eq_zero_iff p X₂ U₀).2 fun x₂ u ↦ by
    rw [hX2U_law, hU_law, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  have h12U : condEntropyBits p X₁ (fun ω ↦ (X₂ ω, U₀ ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun ⟨x₂, u⟩ ↦ if h : ∃ x₁, p.map (fun ω ↦ (X₂ ω, X₁ ω)) (x₂, x₁) ≠ 0 ∧ col (x₁, x₂) = u
          then Classical.choose h else X₁ ω₀, fun ω hω ↦ by
        have hx₂ := ((p.map X₂).mem_support_iff _).1 ((PMF.mem_support_map_iff X₂ p _).2 ⟨ω, hω,
          rfl⟩)
        have hωnz := ((p.map _).mem_support_iff _).1
          ((PMF.mem_support_map_iff (fun ω ↦ (X₂ ω, X₁ ω)) p _).2 ⟨ω, hω, rfl⟩)
        have hex : ∃ x₁, p.map (fun ω ↦ (X₂ ω, X₁ ω)) (X₂ ω, x₁) ≠ 0 ∧ col (x₁, X₂ ω) = U₀ ω :=
          ⟨X₁ ω, hωnz, rfl⟩
        dsimp only; rw [dite_eq_left hex]
        exact ((h2_bij (X₂ ω) hx₂ (U₀ ω)).unique ⟨hωnz, rfl⟩ (Classical.choose_spec hex))⟩
  have h21U : condEntropyBits p X₂ (fun ω ↦ (X₁ ω, U₀ ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
      ⟨fun ⟨x₁, u⟩ ↦ if h : ∃ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0 ∧ col (x₁, x₂) = u
          then Classical.choose h else X₂ ω₀, fun ω hω ↦ by
        have hx₁ := ((p.map X₁).mem_support_iff _).1 ((PMF.mem_support_map_iff X₁ p _).2 ⟨ω, hω,
          rfl⟩)
        have hωnz := ((p.map _).mem_support_iff _).1
          ((PMF.mem_support_map_iff (fun ω ↦ (X₁ ω, X₂ ω)) p _).2 ⟨ω, hω, rfl⟩)
        have hex : ∃ x₂, p.map (fun ω ↦ (X₁ ω, X₂ ω)) (X₁ ω, x₂) ≠ 0 ∧ col (X₁ ω, x₂) = U₀ ω :=
          ⟨X₂ ω, hωnz, rfl⟩
        dsimp only; rw [dite_eq_left hex]
        exact ((h1_bij (X₁ ω) hx₁ (U₀ ω)).unique ⟨hωnz, rfl⟩ (Classical.choose_spec hex))⟩
  exact predCycs_lift hB hBc hX₁ hX₂ hU₀ hU₀c hi1 hi2 h12U h21U
    ((condEntropyBits_eq_zero_iff_exists_fun p _ _).2 ⟨col, fun _ _ ↦ rfl⟩)

/-- Full bidirectional equivalence for $\mathrm{Cycs}(X_1, X_2)$ (`Section 4.1`, line 501). -/
theorem lemma_cycs_iff {Ω α₁ α₂ β : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    {p : PMF Ω} {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2)
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) :
    (∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predCycs (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst)
        (X₁ ∘ Prod.fst) (X₂ ∘ Prod.fst)) ↔
    (IsUniformOnSupport p X₁ ∧ IsUniformOnSupport p X₂ ∧
      IsUniformOnSupport p (fun ω ↦ (X₁ ω, X₂ ω)) ∧ IsTwoRegularBipartiteSupport p X₁ X₂) := by
  classical
  refine ⟨?_, fun ⟨h1, h2, hP, hR⟩ ↦ lemma_cycs_if hB hBc h1 h2 hP hR⟩
  rintro ⟨Aux, _, _, hCycs⟩
  have hfst := prodPMF_map_fst p (PMF.uniformFintype Aux)
  have hBc' : supportCardRV (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) = 2 := by
    rw [supportCardRV_comp_map hfst B, hBc]
  obtain ⟨hU1', hU2', _, _, fwd₂, bwd₂, fwd₁, bwd₁, h1p, h2p, hsupp⟩ := predCycs_sound hBc' hCycs
  have hmapP : (prodPMF p (PMF.uniformFintype Aux)).map (fun z ↦ (X₁ z.1, X₂ z.1)) =
      p.map (fun ω ↦ (X₁ ω, X₂ ω)) := by
    rw [show (fun z : Ω × Aux ↦ (X₁ z.1, X₂ z.1)) = (fun ω ↦ (X₁ ω, X₂ ω)) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hfst]
  refine ⟨(isUniformOnSupport_comp_map hfst X₁).1 hU1',
    (isUniformOnSupport_comp_map hfst X₂).1 hU2',
    (isUniformOnSupport_comp_map hfst (fun ω ↦ (X₁ ω, X₂ ω))).1 (predCycs_pair_uniform hBc' hCycs),
    ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩⟩
  · rw [show (prodPMF p (PMF.uniformFintype Aux)).map (X₁ ∘ Prod.fst) = p.map X₁ from by
      rw [← PMF.map_comp, hfst]] at *
    rw [show (@Finset.filter α₂ (fun x₂ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0)
        (Classical.decPred _) Finset.univ) = {fwd₂ x₁, bwd₂ x₁} from by
      ext x₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hmapP]; exact ⟨fun h ↦ ((hsupp x₁ x₂).1 h).2, fun h ↦ (hsupp x₁ x₂).2 ⟨hx₁, h⟩⟩,
      Finset.card_pair (h1p x₁ hx₁).2.2.1]
  · have hx₂' : (prodPMF p (PMF.uniformFintype Aux)).map (X₂ ∘ Prod.fst) x₂ ≠ 0 := by
      rwa [← PMF.map_comp, hfst]
    rw [show (@Finset.filter α₁ (fun x₁ ↦ p.map (fun ω ↦ (X₁ ω, X₂ ω)) (x₁, x₂) ≠ 0)
        (Classical.decPred _) Finset.univ) = {bwd₁ x₂, fwd₁ x₂} from by
      ext x₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hmapP]; refine ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨hx₁', h2e⟩ := (hsupp x₁ x₂).1 h
        rcases h2e with rfl | rfl
        · exact Or.inl (h1p x₁ hx₁').2.2.2.1.symm
        · exact Or.inr (h1p x₁ hx₁').2.2.2.2.symm
      · rintro (rfl | rfl)
        · exact (hsupp (bwd₁ x₂) x₂).2 ⟨(h2p x₂ hx₂').1, Or.inl (h2p x₂ hx₂').2.2.2.1.symm⟩
        · exact (hsupp (fwd₁ x₂) x₂).2 ⟨(h2p x₂ hx₂').2.1, Or.inr (h2p x₂ hx₂').2.2.2.2.symm⟩,
      Finset.card_pair (h2p x₂ hx₂').2.2.1.symm]

end CycsEquivalence


end Papers.arxiv_2408_02550
