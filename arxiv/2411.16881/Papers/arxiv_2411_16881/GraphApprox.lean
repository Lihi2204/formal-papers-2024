module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Bubble-Diamond Graph Approximations

Inductive multigraph approximations $G_\ell = (V_\ell, E_\ell)$ of the bubble-diamond fractal
$K_b$ for branching parameter $b \ge 1$, together with cell maps $F_i^\ell$, canonical vertex
embeddings $\iota_\ell : V_\ell \hookrightarrow V_{\ell+1}$, finite graph Laplacians
$\Delta_\ell$, renormalized graph energies $\mathcal{E}_\ell$, and discrete summation by parts.

## Main declarations
- `Papers.arxiv_2411_16881.renormConst`: Renormalization constant $r = b / (2b + 1)$.
- `Papers.arxiv_2411_16881.measureWeight`: Self-similar measure weight $\lambda = 1 / (b + 2)$.
- `Papers.arxiv_2411_16881.BDVertex`: Vertex set $V_\ell$ of the level-$\ell$ graph $G_\ell$.
- `Papers.arxiv_2411_16881.BDEdge`: Edge set $E_\ell$ of the level-$\ell$ multigraph $G_\ell$.
- `Papers.arxiv_2411_16881.cellMap`: Gluing cell map $F_i^\ell : V_\ell \to V_{\ell+1}$.
- `Papers.arxiv_2411_16881.embedStep`: Canonical inclusion $\iota_\ell : V_\ell \to V_{\ell+1}$.
- `Papers.arxiv_2411_16881.embedLe`: Multi-step inclusion $V_{\ell_1} \to V_{\ell_2}$ for
  $\ell_1 \le \ell_2$.
- `Papers.arxiv_2411_16881.graphLaplacian`: Finite graph Laplacian $\Delta_\ell f(p)$.
- `Papers.arxiv_2411_16881.graphEnergyLevel`: Renormalized finite graph energy
  $\mathcal{E}_\ell(f)$.
- `Papers.arxiv_2411_16881.energyFormLevel`: Polarized bilinear energy form
  $\mathcal{E}_\ell(f, g)$.
- `Papers.arxiv_2411_16881.energyFormLevel_eq_neg_sum_laplacian`: Discrete summation-by-parts
  identity relating $\mathcal{E}_\ell(f, g)$ and $\Delta_\ell f$.

## Source correspondence
- `def:BubbleDiamondGraphs` (Section 2.1): `BDVertex`, `BDEdge`, `cellMap`, `embedStep`.
- `eq:graphlaplacianfinite` (Section 2.1): `graphLaplacian`.
- `eq:finitegraphenergy` (Section 2.1): `graphEnergyLevel`.
- `eq:polarizationidentity` (Section 2.1): `energyFormLevel`.

## Formalization Notes
- None in this module; see `README.md#formalization-notes` for discrepancies in later
  sections.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_16881

/-- Renormalization constant $r = b / (2b + 1)$ for branching parameter $b$. -/
def renormConst (b : ℕ) : ℝ :=
  (b : ℝ) / (2 * (b : ℝ) + 1)

theorem renormConst_def (b : ℕ) :
    renormConst b = (b : ℝ) / (2 * (b : ℝ) + 1) :=
  rfl

@[simp]
theorem renormConst_one : renormConst 1 = 1 / 3 := by
  rw [renormConst_def]
  norm_num

theorem renormConst_pos {b : ℕ} (hb : 1 ≤ b) : 0 < renormConst b := by
  rw [renormConst_def]
  have hb' : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  positivity

theorem renormConst_lt_half (b : ℕ) : renormConst b < 1 / 2 := by
  rw [renormConst_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Self-similar measure contraction weight $\lambda = 1 / (b + 2)$. -/
def measureWeight (b : ℕ) : ℝ :=
  1 / ((b : ℝ) + 2)

theorem measureWeight_def (b : ℕ) :
    measureWeight b = 1 / ((b : ℝ) + 2) :=
  rfl

@[simp]
theorem measureWeight_one : measureWeight 1 = 1 / 3 := by
  rw [measureWeight_def]
  norm_num

theorem measureWeight_pos (b : ℕ) : 0 < measureWeight b := by
  rw [measureWeight_def]
  positivity

theorem measureWeight_le_third {b : ℕ} (hb : 1 ≤ b) : measureWeight b ≤ 1 / 3 := by
  rw [measureWeight_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hb' : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  linarith

/-- Combined Laplacian scaling ratio $r / (b + 2) = r \lambda$. -/
def laplacianScale (b : ℕ) : ℝ :=
  renormConst b * measureWeight b

theorem laplacianScale_def (b : ℕ) :
    laplacianScale b = renormConst b * measureWeight b :=
  rfl

theorem laplacianScale_eq (b : ℕ) :
    laplacianScale b = (b : ℝ) / ((2 * (b : ℝ) + 1) * ((b : ℝ) + 2)) := by
  rw [laplacianScale_def, renormConst_def, measureWeight_def, div_mul_div_comm, mul_one]

theorem laplacianScale_pos {b : ℕ} (hb : 1 ≤ b) : 0 < laplacianScale b :=
  mul_pos (renormConst_pos hb) (measureWeight_pos b)

/-- Left-inner gluing predicate on `Fin (b + 2) × V` identifying `(b, q₂)` with `(i, q₁)` for
`i < b`. -/
def IsLeftInnerGlue (b : ℕ) {V : Type} (q₁ q₂ : V) (p : Fin (b + 2) × V) : Prop :=
  (p.1.val = b ∧ p.2 = q₂) ∨ (p.1.val < b ∧ p.2 = q₁)

/-- Right-inner gluing predicate on `Fin (b + 2) × V` identifying `(i, q₂)` for `i < b` with
`(b + 1, q₁)`. -/
def IsRightInnerGlue (b : ℕ) {V : Type} (q₁ q₂ : V) (p : Fin (b + 2) × V) : Prop :=
  (p.1.val < b ∧ p.2 = q₂) ∨ (p.1.val = b + 1 ∧ p.2 = q₁)

/-- Equivalence relation gluing `b + 2` copies of a two-pointed set `(V, q₁, q₂)` into a
bubble-diamond cell arrangement. -/
def GlueRel (b : ℕ) {V : Type} (q₁ q₂ : V) (x y : Fin (b + 2) × V) : Prop :=
  x = y ∨ (IsLeftInnerGlue b q₁ q₂ x ∧ IsLeftInnerGlue b q₁ q₂ y) ∨
    (IsRightInnerGlue b q₁ q₂ x ∧ IsRightInnerGlue b q₁ q₂ y)

theorem isLeftInnerGlue_disjoint_right {b : ℕ} {V : Type} {q₁ q₂ : V} (hq : q₁ ≠ q₂)
    {x : Fin (b + 2) × V} (hL : IsLeftInnerGlue b q₁ q₂ x)
    (hR : IsRightInnerGlue b q₁ q₂ x) : False := by
  rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · exact hq (h2.symm.trans h4)
  · omega

/-- `GlueRel b q₁ q₂` is an equivalence relation whenever `q₁ ≠ q₂`. -/
theorem glueRel_equivalence (b : ℕ) {V : Type} {q₁ q₂ : V} (hq : q₁ ≠ q₂) :
    Equivalence (GlueRel b q₁ q₂) where
  refl _ := Or.inl rfl
  symm h := by
    rcases h with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr ⟨hy, hx⟩)
  trans hxy hyz := by
    rcases hxy with rfl | ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, hzL⟩ | ⟨hyR, _⟩
      · exact Or.inr (Or.inl ⟨hxL, hyL⟩)
      · exact Or.inr (Or.inl ⟨hxL, hzL⟩)
      · exact False.elim (isLeftInnerGlue_disjoint_right hq hyL hyR)
    · rcases hyz with rfl | ⟨hyL, _⟩ | ⟨_, hzR⟩
      · exact Or.inr (Or.inr ⟨hxR, hyR⟩)
      · exact False.elim (isLeftInnerGlue_disjoint_right hq hyL hyR)
      · exact Or.inr (Or.inr ⟨hxR, hzR⟩)

instance instDecidableIsLeftInnerGlue (b : ℕ) {V : Type} [DecidableEq V] (q₁ q₂ : V)
    (p : Fin (b + 2) × V) : Decidable (IsLeftInnerGlue b q₁ q₂ p) := by
  unfold IsLeftInnerGlue
  infer_instance

instance instDecidableIsRightInnerGlue (b : ℕ) {V : Type} [DecidableEq V] (q₁ q₂ : V)
    (p : Fin (b + 2) × V) : Decidable (IsRightInnerGlue b q₁ q₂ p) := by
  unfold IsRightInnerGlue
  infer_instance

instance instDecidableGlueRel (b : ℕ) {V : Type} [DecidableEq V] (q₁ q₂ : V) :
    DecidableRel (GlueRel b q₁ q₂) := by
  intro x y
  unfold GlueRel
  infer_instance

/-- Inductive bundle carrying the vertex set `V_ℓ`, distinguished endpoints `q₁, q₂`, and
decidable finite typeclass instances at level `ℓ`. -/
structure BDLevelData (b : ℕ) where
  /-- Vertex carrier at level `ℓ`. -/
  V : Type
  /-- Decidable equality on vertices. -/
  dec : DecidableEq V
  /-- Finiteness of the vertex set. -/
  fin : Fintype V
  /-- Left boundary vertex `q₁`. -/
  q₁ : V
  /-- Right boundary vertex `q₂`. -/
  q₂ : V
  /-- Distinctness of the two boundary vertices. -/
  q₁_ne_q₂ : q₁ ≠ q₂

/-- Base level `ℓ = 0` data with two vertices `V₀ = {q₁, q₂}`. -/
def bdLevelZero (b : ℕ) : BDLevelData b where
  V := Fin 2
  dec := inferInstance
  fin := inferInstance
  q₁ := 0
  q₂ := 1
  q₁_ne_q₂ := by decide

/-- Setoid gluing `b + 2` copies of level `D`. -/
def bdStepSetoid (b : ℕ) (D : BDLevelData b) : Setoid (Fin (b + 2) × D.V) where
  r := GlueRel b D.q₁ D.q₂
  iseqv := glueRel_equivalence b D.q₁_ne_q₂

theorem bdStep_q₁_ne_q₂ (b : ℕ) (D : BDLevelData b) :
    Quotient.mk (bdStepSetoid b D) (⟨b, by omega⟩, D.q₁) ≠
      Quotient.mk (bdStepSetoid b D) (⟨b + 1, by omega⟩, D.q₂) := by
  intro h
  have hrel : GlueRel b D.q₁ D.q₂ (⟨b, by omega⟩, D.q₁) (⟨b + 1, by omega⟩, D.q₂) :=
    Quotient.exact h
  rcases hrel with h1 | ⟨hL, _⟩ | ⟨hR, _⟩
  · have := congrArg (fun p ↦ p.1.val) h1
    dsimp at this
    omega
  · rcases hL with ⟨_, hq⟩ | ⟨hlt, _⟩
    · exact D.q₁_ne_q₂ hq
    · dsimp at hlt
      omega
  · rcases hR with ⟨hlt, _⟩ | ⟨heq, _⟩
    · dsimp at hlt
      omega
    · dsimp at heq
      omega

/-- Inductive step from level `ℓ` to `ℓ + 1` gluing `b + 2` copies of `D`. -/
def bdLevelSucc (b : ℕ) (D : BDLevelData b) : BDLevelData b :=
  let _ : DecidableEq D.V := D.dec
  let _ : Fintype D.V := D.fin
  let _ : DecidableRel (bdStepSetoid b D).r := instDecidableGlueRel b D.q₁ D.q₂
  { V := Quotient (bdStepSetoid b D)
    dec := Quotient.decidableEq
    fin := Quotient.fintype (bdStepSetoid b D)
    q₁ := Quotient.mk (bdStepSetoid b D) (⟨b, by omega⟩, D.q₁)
    q₂ := Quotient.mk (bdStepSetoid b D) (⟨b + 1, by omega⟩, D.q₂)
    q₁_ne_q₂ := bdStep_q₁_ne_q₂ b D }

/-- Inductive level-`ℓ` bubble-diamond graph data. -/
def bdLevel (b : ℕ) : ℕ → BDLevelData b
  | 0 => bdLevelZero b
  | ℓ + 1 => bdLevelSucc b (bdLevel b ℓ)

/-- Vertex set $V_\ell$ of the level-$\ell$ bubble-diamond graph $G_\ell$. -/
abbrev BDVertex (b ℓ : ℕ) : Type :=
  (bdLevel b ℓ).V

instance instDecidableEqBDVertex (b ℓ : ℕ) : DecidableEq (BDVertex b ℓ) :=
  (bdLevel b ℓ).dec

instance instFintypeBDVertex (b ℓ : ℕ) : Fintype (BDVertex b ℓ) :=
  (bdLevel b ℓ).fin

/-- Left boundary vertex $q_1 \in V_\ell$. -/
def q1Vertex (b ℓ : ℕ) : BDVertex b ℓ :=
  (bdLevel b ℓ).q₁

/-- Right boundary vertex $q_2 \in V_\ell$. -/
def q2Vertex (b ℓ : ℕ) : BDVertex b ℓ :=
  (bdLevel b ℓ).q₂

theorem q1Vertex_ne_q2Vertex (b ℓ : ℕ) : q1Vertex b ℓ ≠ q2Vertex b ℓ :=
  (bdLevel b ℓ).q₁_ne_q₂

/-- Gluing cell map $F_i^\ell : V_\ell \to V_{\ell+1}$ embedding copy $i \in \mathrm{Fin}(b + 2)$
of $G_\ell$ into $G_{\ell+1}$. -/
def cellMap (b ℓ : ℕ) (i : Fin (b + 2)) (v : BDVertex b ℓ) : BDVertex b (ℓ + 1) :=
  Quotient.mk (bdStepSetoid b (bdLevel b ℓ)) (i, v)

/-- Left interior junction vertex $p_1 = F_{b+1}^\ell(q_2)$ in $V_{\ell+1}$. -/
def innerLeftVertex (b ℓ : ℕ) : BDVertex b (ℓ + 1) :=
  cellMap b ℓ ⟨b, by omega⟩ (q2Vertex b ℓ)

/-- Right interior junction vertex $p_2 = F_{b+2}^\ell(q_1)$ in $V_{\ell+1}$. -/
def innerRightVertex (b ℓ : ℕ) : BDVertex b (ℓ + 1) :=
  cellMap b ℓ ⟨b + 1, by omega⟩ (q1Vertex b ℓ)

@[simp]
theorem cellMap_left_q1 (b ℓ : ℕ) :
    cellMap b ℓ ⟨b, by omega⟩ (q1Vertex b ℓ) = q1Vertex b (ℓ + 1) :=
  rfl

@[simp]
theorem cellMap_right_q2 (b ℓ : ℕ) :
    cellMap b ℓ ⟨b + 1, by omega⟩ (q2Vertex b ℓ) = q2Vertex b (ℓ + 1) :=
  rfl

theorem cellMap_middle_q1 (b ℓ : ℕ) (i : Fin (b + 2)) (hi : i.val < b) :
    cellMap b ℓ i (q1Vertex b ℓ) = innerLeftVertex b ℓ := by
  apply Quotient.sound
  have hx : IsLeftInnerGlue b (bdLevel b ℓ).q₁ (bdLevel b ℓ).q₂ (i, q1Vertex b ℓ) :=
    Or.inr ⟨hi, rfl⟩
  have hy : IsLeftInnerGlue b (bdLevel b ℓ).q₁ (bdLevel b ℓ).q₂
      (⟨b, by omega⟩, q2Vertex b ℓ) :=
    Or.inl ⟨rfl, rfl⟩
  exact Or.inr (Or.inl ⟨hx, hy⟩)

theorem cellMap_middle_q2 (b ℓ : ℕ) (i : Fin (b + 2)) (hi : i.val < b) :
    cellMap b ℓ i (q2Vertex b ℓ) = innerRightVertex b ℓ := by
  apply Quotient.sound
  have hx : IsRightInnerGlue b (bdLevel b ℓ).q₁ (bdLevel b ℓ).q₂ (i, q2Vertex b ℓ) :=
    Or.inl ⟨hi, rfl⟩
  have hy : IsRightInnerGlue b (bdLevel b ℓ).q₁ (bdLevel b ℓ).q₂
      (⟨b + 1, by omega⟩, q1Vertex b ℓ) :=
    Or.inr ⟨rfl, rfl⟩
  exact Or.inr (Or.inr ⟨hx, hy⟩)

theorem innerLeftVertex_ne_innerRightVertex (b ℓ : ℕ) :
    innerLeftVertex b ℓ ≠ innerRightVertex b ℓ := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b, by omega⟩, q2Vertex b ℓ) (⟨b + 1, by omega⟩, q1Vertex b ℓ) :=
    Quotient.exact h
  have hL : IsLeftInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) (⟨b, by omega⟩, q2Vertex b ℓ) :=
    Or.inl ⟨rfl, rfl⟩
  have hR : IsRightInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) (⟨b, by omega⟩, q2Vertex b ℓ) := by
    rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
    · have := congrArg (fun p ↦ p.1.val) h1
      dsimp at this
      omega
    · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
    · exact hxR
  exact isLeftInnerGlue_disjoint_right (q1Vertex_ne_q2Vertex b ℓ) hL hR

theorem cellMap_injective (b ℓ : ℕ) (i : Fin (b + 2)) :
    Function.Injective (cellMap b ℓ i) := by
  intro u v h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ) (i, u) (i, v) :=
    Quotient.exact h
  rcases hrel with h1 | ⟨hL1, hL2⟩ | ⟨hR1, hR2⟩
  · exact congrArg Prod.snd h1
  · rcases hL1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hL2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2.trans h4.symm
    · dsimp at h1 h3; omega
    · dsimp at h1 h3; omega
    · exact h2.trans h4.symm
  · rcases hR1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h2.trans h4.symm
    · dsimp at h1 h3; omega
    · dsimp at h1 h3; omega
    · exact h2.trans h4.symm

/-- Bundled level-`ℓ` inclusion step together with endpoint preservation proofs. -/
structure EmbedStepData (b ℓ : ℕ) where
  /-- Vertex inclusion `V_ℓ → V_{ℓ+1}`. -/
  toFun : BDVertex b ℓ → BDVertex b (ℓ + 1)
  /-- Preservation of `q₁`. -/
  map_q1 : toFun (q1Vertex b ℓ) = q1Vertex b (ℓ + 1)
  /-- Preservation of `q₂`. -/
  map_q2 : toFun (q2Vertex b ℓ) = q2Vertex b (ℓ + 1)

/-- Inductive construction of `EmbedStepData b ℓ`. -/
def embedStepData (b : ℕ) : (ℓ : ℕ) → EmbedStepData b ℓ
  | 0 =>
      { toFun := fun v ↦ if v = q1Vertex b 0 then q1Vertex b 1 else q2Vertex b 1
        map_q1 := by simp
        map_q2 := by simp [(q1Vertex_ne_q2Vertex b 0).symm] }
  | ℓ + 1 =>
      let prev := embedStepData b ℓ
      { toFun := fun v ↦
          Quotient.liftOn v
            (fun p ↦ cellMap b (ℓ + 1) p.1 (prev.toFun p.2))
            (by
              intro x y h
              rcases h with rfl | ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
              · rfl
              · have hx' : IsLeftInnerGlue b (q1Vertex b (ℓ + 1)) (q2Vertex b (ℓ + 1))
                    (x.1, prev.toFun x.2) := by
                  rcases hxL with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, by rw [h2]; exact prev.map_q2⟩
                  · exact Or.inr ⟨h1, by rw [h2]; exact prev.map_q1⟩
                have hy' : IsLeftInnerGlue b (q1Vertex b (ℓ + 1)) (q2Vertex b (ℓ + 1))
                    (y.1, prev.toFun y.2) := by
                  rcases hyL with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, by rw [h2]; exact prev.map_q2⟩
                  · exact Or.inr ⟨h1, by rw [h2]; exact prev.map_q1⟩
                exact Quotient.sound (Or.inr (Or.inl ⟨hx', hy'⟩))
              · have hx' : IsRightInnerGlue b (q1Vertex b (ℓ + 1)) (q2Vertex b (ℓ + 1))
                    (x.1, prev.toFun x.2) := by
                  rcases hxR with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, by rw [h2]; exact prev.map_q2⟩
                  · exact Or.inr ⟨h1, by rw [h2]; exact prev.map_q1⟩
                have hy' : IsRightInnerGlue b (q1Vertex b (ℓ + 1)) (q2Vertex b (ℓ + 1))
                    (y.1, prev.toFun y.2) := by
                  rcases hyR with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, by rw [h2]; exact prev.map_q2⟩
                  · exact Or.inr ⟨h1, by rw [h2]; exact prev.map_q1⟩
                exact Quotient.sound (Or.inr (Or.inr ⟨hx', hy'⟩)))
        map_q1 := by
          change cellMap b (ℓ + 1) ⟨b, by omega⟩ (prev.toFun (q1Vertex b ℓ)) = q1Vertex b (ℓ + 2)
          rw [prev.map_q1]
          rfl
        map_q2 := by
          change cellMap b (ℓ + 1) ⟨b + 1, by omega⟩ (prev.toFun (q2Vertex b ℓ)) =
            q2Vertex b (ℓ + 2)
          rw [prev.map_q2]
          rfl }

/-- Canonical inclusion $\iota_\ell : V_\ell \to V_{\ell+1}$ identifying $V_\ell$ as a subset of
$V_{\ell+1}$. -/
def embedStep (b ℓ : ℕ) (v : BDVertex b ℓ) : BDVertex b (ℓ + 1) :=
  (embedStepData b ℓ).toFun v

@[simp]
theorem embedStep_q1Vertex (b ℓ : ℕ) :
    embedStep b ℓ (q1Vertex b ℓ) = q1Vertex b (ℓ + 1) :=
  (embedStepData b ℓ).map_q1

@[simp]
theorem embedStep_q2Vertex (b ℓ : ℕ) :
    embedStep b ℓ (q2Vertex b ℓ) = q2Vertex b (ℓ + 1) :=
  (embedStepData b ℓ).map_q2

@[simp]
theorem embedStep_cellMap (b ℓ : ℕ) (i : Fin (b + 2)) (v : BDVertex b ℓ) :
    embedStep b (ℓ + 1) (cellMap b ℓ i v) = cellMap b (ℓ + 1) i (embedStep b ℓ v) :=
  rfl

theorem embedStep_injective (b : ℕ) : (ℓ : ℕ) → Function.Injective (embedStep b ℓ)
  | 0 => by
      intro x y h
      change Fin 2 at x y
      simp only [embedStep, embedStepData] at h
      split_ifs at h with hx hy hy
      · exact hx.trans hy.symm
      · exact False.elim (q1Vertex_ne_q2Vertex b 1 h)
      · exact False.elim (q1Vertex_ne_q2Vertex b 1 h.symm)
      · fin_cases x <;> fin_cases y <;>
          first
          | rfl
          | exact False.elim (hx rfl)
          | exact False.elim (hy rfl)
  | k + 1 => by
      intro x y h
      refine Quotient.inductionOn₂ x y (fun p q h ↦ ?_) h
      have hrel : GlueRel b (q1Vertex b (k + 1)) (q2Vertex b (k + 1))
          (p.1, embedStep b k p.2) (q.1, embedStep b k q.2) :=
        Quotient.exact h
      apply Quotient.sound
      rcases hrel with h1 | ⟨hpL, hqL⟩ | ⟨hpR, hqR⟩
      · rcases Prod.mk.inj h1 with ⟨hi, hv⟩
        exact Or.inl (Prod.ext hi (embedStep_injective b k hv))
      · refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rcases hpL with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, embedStep_injective b k (h2.trans (embedStep_q2Vertex b k).symm)⟩
          · exact Or.inr ⟨h1, embedStep_injective b k (h2.trans (embedStep_q1Vertex b k).symm)⟩
        · rcases hqL with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, embedStep_injective b k (h2.trans (embedStep_q2Vertex b k).symm)⟩
          · exact Or.inr ⟨h1, embedStep_injective b k (h2.trans (embedStep_q1Vertex b k).symm)⟩
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rcases hpR with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, embedStep_injective b k (h2.trans (embedStep_q2Vertex b k).symm)⟩
          · exact Or.inr ⟨h1, embedStep_injective b k (h2.trans (embedStep_q1Vertex b k).symm)⟩
        · rcases hqR with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, embedStep_injective b k (h2.trans (embedStep_q2Vertex b k).symm)⟩
          · exact Or.inr ⟨h1, embedStep_injective b k (h2.trans (embedStep_q1Vertex b k).symm)⟩

/-- Canonical multi-step inclusion $V_{\ell_1} \to V_{\ell_2}$ for $\ell_1 \le \ell_2$. -/
def embedLe (b ℓ₁ : ℕ) : (ℓ₂ : ℕ) → ℓ₁ ≤ ℓ₂ → BDVertex b ℓ₁ → BDVertex b ℓ₂
  | 0, h, v => (Nat.le_zero.mp h) ▸ v
  | k + 1, h, v =>
      if hlt : ℓ₁ ≤ k then
        embedStep b k (embedLe b ℓ₁ k hlt v)
      else
        (by omega : ℓ₁ = k + 1) ▸ v

@[simp]
theorem embedLe_refl (b ℓ : ℕ) (h : ℓ ≤ ℓ) (v : BDVertex b ℓ) :
    embedLe b ℓ ℓ h v = v := by
  cases ℓ with
  | zero => rfl
  | succ k =>
      simp only [embedLe, Nat.not_le_of_gt (Nat.lt_succ_self k), ↓reduceDIte]

theorem embedLe_succ_right (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (h' : ℓ₁ ≤ ℓ₂ + 1)
    (v : BDVertex b ℓ₁) :
    embedLe b ℓ₁ (ℓ₂ + 1) h' v = embedStep b ℓ₂ (embedLe b ℓ₁ ℓ₂ h v) := by
  simp only [embedLe]
  split_ifs
  rfl

theorem embedLe_trans (b ℓ₁ ℓ₂ ℓ₃ : ℕ) (h₁ : ℓ₁ ≤ ℓ₂) (h₂ : ℓ₂ ≤ ℓ₃)
    (h₃ : ℓ₁ ≤ ℓ₃) (v : BDVertex b ℓ₁) :
    embedLe b ℓ₁ ℓ₃ h₃ v = embedLe b ℓ₂ ℓ₃ h₂ (embedLe b ℓ₁ ℓ₂ h₁ v) := by
  induction ℓ₃ with
  | zero =>
      obtain rfl : ℓ₂ = 0 := Nat.le_zero.mp h₂
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h₁
      simp
  | succ k ih =>
      by_cases hk2 : ℓ₂ ≤ k
      · have hk1 : ℓ₁ ≤ k := h₁.trans hk2
        rw [embedLe_succ_right b ℓ₁ k hk1 h₃, embedLe_succ_right b ℓ₂ k hk2 h₂, ih hk2 hk1]
      · obtain rfl : ℓ₂ = k + 1 := by omega
        simp

theorem embedLe_injective (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) :
    Function.Injective (embedLe b ℓ₁ ℓ₂ h) := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      intro x y hxy
      simpa using hxy
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · intro x y hxy
        rw [embedLe_succ_right b ℓ₁ k hk h, embedLe_succ_right b ℓ₁ k hk h] at hxy
        exact ih hk (embedStep_injective b k hxy)
      · obtain rfl : ℓ₁ = k + 1 := by omega
        intro x y hxy
        simpa using hxy

@[simp]
theorem embedLe_q1Vertex (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) :
    embedLe b ℓ₁ ℓ₂ h (q1Vertex b ℓ₁) = q1Vertex b ℓ₂ := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [embedLe_succ_right b ℓ₁ k hk h, ih hk, embedStep_q1Vertex]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

@[simp]
theorem embedLe_q2Vertex (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) :
    embedLe b ℓ₁ ℓ₂ h (q2Vertex b ℓ₁) = q2Vertex b ℓ₂ := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [embedLe_succ_right b ℓ₁ k hk h, ih hk, embedStep_q2Vertex]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

/-- Edge set $E_\ell$ of the level-$\ell$ bubble-diamond multigraph $G_\ell$. -/
def BDEdge (b : ℕ) : ℕ → Type
  | 0 => Unit
  | ℓ + 1 => Fin (b + 2) × BDEdge b ℓ

instance instDecidableEqBDEdge (b : ℕ) : (ℓ : ℕ) → DecidableEq (BDEdge b ℓ)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | ℓ + 1 =>
      let _ := instDecidableEqBDEdge b ℓ
      inferInstanceAs (DecidableEq (Fin (b + 2) × BDEdge b ℓ))

instance instFintypeBDEdge (b : ℕ) : (ℓ : ℕ) → Fintype (BDEdge b ℓ)
  | 0 => inferInstanceAs (Fintype Unit)
  | ℓ + 1 =>
      let _ := instFintypeBDEdge b ℓ
      inferInstanceAs (Fintype (Fin (b + 2) × BDEdge b ℓ))

/-- Left endpoint of an edge in $G_\ell$. -/
def bdSrc (b : ℕ) : (ℓ : ℕ) → BDEdge b ℓ → BDVertex b ℓ
  | 0, _ => q1Vertex b 0
  | ℓ + 1, (i, e) => cellMap b ℓ i (bdSrc b ℓ e)

theorem bdSrc_zero (b : ℕ) (e : BDEdge b 0) : bdSrc b 0 e = q1Vertex b 0 := rfl

theorem bdSrc_succ (b ℓ : ℕ) (i : Fin (b + 2)) (e : BDEdge b ℓ) :
    bdSrc b (ℓ + 1) (i, e) = cellMap b ℓ i (bdSrc b ℓ e) := rfl

/-- Right endpoint of an edge in $G_\ell$. -/
def bdDst (b : ℕ) : (ℓ : ℕ) → BDEdge b ℓ → BDVertex b ℓ
  | 0, _ => q2Vertex b 0
  | ℓ + 1, (i, e) => cellMap b ℓ i (bdDst b ℓ e)

theorem bdDst_zero (b : ℕ) (e : BDEdge b 0) : bdDst b 0 e = q2Vertex b 0 := rfl

theorem bdDst_succ (b ℓ : ℕ) (i : Fin (b + 2)) (e : BDEdge b ℓ) :
    bdDst b (ℓ + 1) (i, e) = cellMap b ℓ i (bdDst b ℓ e) := rfl

theorem bdSrc_ne_bdDst (b : ℕ) : (ℓ : ℕ) → (e : BDEdge b ℓ) → bdSrc b ℓ e ≠ bdDst b ℓ e
  | 0, _ => q1Vertex_ne_q2Vertex b 0
  | k + 1, (i, e) => by
      intro h
      exact bdSrc_ne_bdDst b k e (cellMap_injective b k i h)

theorem card_bdEdge (b ℓ : ℕ) : Fintype.card (BDEdge b ℓ) = (b + 2) ^ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
      change Fintype.card (Fin (b + 2) × BDEdge b ℓ) = (b + 2) ^ (ℓ + 1)
      rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- Multigraph degree $\deg(p)$ of a vertex $p \in V_\ell$ in $G_\ell$. -/
def bdDeg (b ℓ : ℕ) (p : BDVertex b ℓ) : ℕ :=
  (Finset.univ.filter (fun e : BDEdge b ℓ ↦ bdSrc b ℓ e = p ∨ bdDst b ℓ e = p)).card

theorem bdDeg_def (b ℓ : ℕ) (p : BDVertex b ℓ) :
    bdDeg b ℓ p =
      (Finset.univ.filter (fun e : BDEdge b ℓ ↦ bdSrc b ℓ e = p ∨ bdDst b ℓ e = p)).card := rfl

/-- Neighbor vertex opposite $p$ along an edge $e \in E_\ell$. -/
def bdOtherEnd (b ℓ : ℕ) (e : BDEdge b ℓ) (p : BDVertex b ℓ) : BDVertex b ℓ :=
  if bdSrc b ℓ e = p then bdDst b ℓ e else bdSrc b ℓ e

theorem bdOtherEnd_def (b ℓ : ℕ) (e : BDEdge b ℓ) (p : BDVertex b ℓ) :
    bdOtherEnd b ℓ e p = if bdSrc b ℓ e = p then bdDst b ℓ e else bdSrc b ℓ e := rfl

/-- Finite graph Laplacian $\Delta_\ell f(p)$ on $G_\ell$ (`eq:graphlaplacianfinite`). -/
def graphLaplacian (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) (p : BDVertex b ℓ) : ℝ :=
  ((Finset.univ.filter (fun e : BDEdge b ℓ ↦ bdSrc b ℓ e = p ∨ bdDst b ℓ e = p)).sum
      (fun e ↦ f (bdOtherEnd b ℓ e p)) / (bdDeg b ℓ p : ℝ)) - f p

theorem graphLaplacian_def (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) (p : BDVertex b ℓ) :
    graphLaplacian b ℓ f p =
      ((Finset.univ.filter (fun e : BDEdge b ℓ ↦ bdSrc b ℓ e = p ∨ bdDst b ℓ e = p)).sum
          (fun e ↦ f (bdOtherEnd b ℓ e p)) / (bdDeg b ℓ p : ℝ)) - f p := rfl

/-- Renormalized finite graph energy $\mathcal{E}_\ell(f)$ (`eq:finitegraphenergy`). -/
def graphEnergyLevel (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) : ℝ :=
  (renormConst b) ^ (-(ℓ : ℤ)) *
    ∑ e : BDEdge b ℓ, (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) ^ 2

theorem graphEnergyLevel_def (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) :
    graphEnergyLevel b ℓ f =
      (renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ e : BDEdge b ℓ, (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) ^ 2 := rfl

/-- Polarized bilinear energy form $\mathcal{E}_\ell(f, g)$ (`eq:polarizationidentity`). -/
def energyFormLevel (b ℓ : ℕ) (f g : BDVertex b ℓ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (graphEnergyLevel b ℓ (f + g) - graphEnergyLevel b ℓ (f - g))

theorem energyFormLevel_def (b ℓ : ℕ) (f g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ f g =
      (1 / 4 : ℝ) * (graphEnergyLevel b ℓ (f + g) - graphEnergyLevel b ℓ (f - g)) := rfl

theorem graphEnergyLevel_nonneg {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) (f : BDVertex b ℓ → ℝ) :
    0 ≤ graphEnergyLevel b ℓ f := by
  unfold graphEnergyLevel
  have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
  exact mul_nonneg hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem energyFormLevel_eq_sum (b ℓ : ℕ) (f g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ f g =
      (renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ e : BDEdge b ℓ,
          (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * (g (bdSrc b ℓ e) - g (bdDst b ℓ e)) := by
  unfold energyFormLevel graphEnergyLevel
  have hterm :
      ∑ e : BDEdge b ℓ,
        (((f + g) (bdSrc b ℓ e) - (f + g) (bdDst b ℓ e)) ^ 2 -
          ((f - g) (bdSrc b ℓ e) - (f - g) (bdDst b ℓ e)) ^ 2) =
      ∑ e : BDEdge b ℓ,
        4 * ((f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * (g (bdSrc b ℓ e) - g (bdDst b ℓ e))) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, hterm, ← Finset.mul_sum]
  ring

theorem energyFormLevel_self (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ f f = graphEnergyLevel b ℓ f := by
  rw [energyFormLevel_eq_sum, graphEnergyLevel]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem energyFormLevel_symm (b ℓ : ℕ) (f g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ f g = energyFormLevel b ℓ g f := by
  simp only [energyFormLevel_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem graphEnergyLevel_zero (b : ℕ) (f : BDVertex b 0 → ℝ) :
    graphEnergyLevel b 0 f = (f (q1Vertex b 0) - f (q2Vertex b 0)) ^ 2 := by
  unfold graphEnergyLevel
  change (renormConst b) ^ (0 : ℤ) *
    ∑ _ : Unit, (f (q1Vertex b 0) - f (q2Vertex b 0)) ^ 2 = _
  simp

theorem graphEnergyLevel_succ {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) (f : BDVertex b (ℓ + 1) → ℝ) :
    graphEnergyLevel b (ℓ + 1) f =
      (renormConst b)⁻¹ * ∑ i : Fin (b + 2), graphEnergyLevel b ℓ (f ∘ cellMap b ℓ i) := by
  unfold graphEnergyLevel
  change (renormConst b) ^ (-((ℓ + 1 : ℕ) : ℤ)) *
      ∑ p : Fin (b + 2) × BDEdge b ℓ,
        (f (cellMap b ℓ p.1 (bdSrc b ℓ p.2)) - f (cellMap b ℓ p.1 (bdDst b ℓ p.2))) ^ 2 =
    (renormConst b)⁻¹ * ∑ i : Fin (b + 2),
      ((renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ e : BDEdge b ℓ,
          (f (cellMap b ℓ i (bdSrc b ℓ e)) - f (cellMap b ℓ i (bdDst b ℓ e))) ^ 2)
  rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  have hr : renormConst b ≠ 0 := (renormConst_pos hb).ne'
  have hpow : (renormConst b) ^ (-((ℓ + 1 : ℕ) : ℤ)) =
      (renormConst b)⁻¹ * (renormConst b) ^ (-(ℓ : ℤ)) := by
    have h1 : (-((ℓ + 1 : ℕ) : ℤ)) = -1 + -(ℓ : ℤ) := by omega
    rw [h1, zpow_add₀ hr, zpow_neg_one]
  rw [hpow]
  ring

/-- Discrete summation-by-parts identity on $G_\ell$:
$\mathcal{E}_\ell(f, g) = -r^{-\ell} \sum_{p \in V_\ell} \deg_\ell(p) \Delta_\ell f(p) g(p)$
whenever every vertex has positive degree. -/
theorem energyFormLevel_eq_neg_sum_laplacian (b ℓ : ℕ)
    (hdeg : ∀ p : BDVertex b ℓ, 0 < bdDeg b ℓ p) (f g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ f g =
      -(renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ p : BDVertex b ℓ, (bdDeg b ℓ p : ℝ) * graphLaplacian b ℓ f p * g p := by
  rw [energyFormLevel_eq_sum]
  have hvertex : ∀ p : BDVertex b ℓ,
      (bdDeg b ℓ p : ℝ) * graphLaplacian b ℓ f p * g p =
        ∑ e : BDEdge b ℓ,
          (if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
            (f (bdOtherEnd b ℓ e p) - f p) * g p
          else 0) := by
    intro p
    have hd : (bdDeg b ℓ p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg p).ne'
    unfold graphLaplacian
    rw [mul_sub, mul_div_cancel₀ _ hd, ← Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun e : BDEdge b ℓ ↦ bdSrc b ℓ e = p ∨ bdDst b ℓ e = p)).sum
          (fun _ ↦ f p)) = (bdDeg b ℓ p : ℝ) * f p := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [← hcard, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [hvertex]
  rw [Finset.sum_comm]
  have hedge : ∀ e : BDEdge b ℓ,
      -(∑ p : BDVertex b ℓ,
        if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
          (f (bdOtherEnd b ℓ e p) - f p) * g p
        else 0) =
      (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * (g (bdSrc b ℓ e) - g (bdDst b ℓ e)) := by
    intro e
    have hne : bdSrc b ℓ e ≠ bdDst b ℓ e := bdSrc_ne_bdDst b ℓ e
    have hsplit : ∀ p : BDVertex b ℓ,
        (if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
          (f (bdOtherEnd b ℓ e p) - f p) * g p
        else 0) =
        (if p = bdSrc b ℓ e then (f (bdDst b ℓ e) - f (bdSrc b ℓ e)) * g (bdSrc b ℓ e) else 0) +
        (if p = bdDst b ℓ e then (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * g (bdDst b ℓ e) else 0) := by
      intro p
      by_cases hs : p = bdSrc b ℓ e
      · subst hs
        simp [hne, bdOtherEnd]
      · by_cases hd : p = bdDst b ℓ e
        · subst hd
          simp [hne, hne.symm, bdOtherEnd]
        · have h1 : ¬ (bdSrc b ℓ e = p ∨ bdDst b ℓ e = p) := by
            push Not
            exact ⟨Ne.symm hs, Ne.symm hd⟩
          simp [h1, hs, hd]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hsum :
      -(∑ e : BDEdge b ℓ, ∑ p : BDVertex b ℓ,
          if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
            (f (bdOtherEnd b ℓ e p) - f p) * g p
          else 0) =
      ∑ e : BDEdge b ℓ,
        (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * (g (bdSrc b ℓ e) - g (bdDst b ℓ e)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hedge e
  calc
    (renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ e : BDEdge b ℓ,
          (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) * (g (bdSrc b ℓ e) - g (bdDst b ℓ e)) =
      (renormConst b) ^ (-(ℓ : ℤ)) *
        (-(∑ e : BDEdge b ℓ, ∑ p : BDVertex b ℓ,
          if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
            (f (bdOtherEnd b ℓ e p) - f p) * g p
          else 0)) := by rw [hsum]
    _ = -(renormConst b) ^ (-(ℓ : ℤ)) *
          ∑ e : BDEdge b ℓ, ∑ p : BDVertex b ℓ,
            if bdSrc b ℓ e = p ∨ bdDst b ℓ e = p then
              (f (bdOtherEnd b ℓ e p) - f p) * g p
            else 0 := by ring

end Papers.arxiv_2411_16881
