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

public import Papers.arxiv_2411_16881.SelfSimilarMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left-Right Symmetry, Harmonic Basis Integrals, and Tent Functions

Reflection symmetry of $K_b$ and $\mu$, evaluation of the fundamental harmonic integrals
$\int_{K_b} f_{01}\,d\mu = \int_{K_b} f_{02}\,d\mu = 1/2$, cell-level degree counts, and
exact mass and energy formulas for the piecewise harmonic tent functions $\psi_x^{(m)}$.

## Main declarations
- `Papers.arxiv_2411_16881.reflectCell`: Cell reflection swapping $F_{b+1}$ and $F_{b+2}$.
- `Papers.arxiv_2411_16881.reflectVertex`: Reflection involution on $V_\ell$.
- `Papers.arxiv_2411_16881.reflectFractal`: Reflection isometry on $K_b$.
- `Papers.arxiv_2411_16881.integral_harmonicBasis01`: $\int_{K_b} f_{01}\,d\mu = 1/2$.
- `Papers.arxiv_2411_16881.integral_harmonicBasis02`: $\int_{K_b} f_{02}\,d\mu = 1/2$.
- `Papers.arxiv_2411_16881.integral_tentFunction_interior`:
  $\int_{K_b} \psi_x^{(m)}\,d\mu = \frac{b + 1}{2(b + 2)^m}$ for $x \in V_m \setminus V_0$.
- `Papers.arxiv_2411_16881.energyForm_tentFunction`:
  $\mathcal{E}(\psi_x^{(m)}, u) = -r^{-m}\deg_m(x)\Delta_m u(x)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_16881

open Filter MeasureTheory Topology

/-- Cell index reflection swapping the two boundary cells $b$ and $b + 1$ while fixing the
$b$ middle cells $0, \dots, b - 1$. -/
def reflectCell (b : ℕ) (i : Fin (b + 2)) : Fin (b + 2) :=
  if i.val = b then ⟨b + 1, by omega⟩
  else if i.val = b + 1 then ⟨b, by omega⟩
  else i

@[simp]
theorem reflectCell_involutive (b : ℕ) : Function.Involutive (reflectCell b) := by
  intro i
  unfold reflectCell
  split_ifs <;> ext <;> simp_all

@[simp]
theorem reflectCell_left (b : ℕ) :
    reflectCell b ⟨b, by omega⟩ = ⟨b + 1, by omega⟩ := by
  simp [reflectCell]

@[simp]
theorem reflectCell_right (b : ℕ) :
    reflectCell b ⟨b + 1, by omega⟩ = ⟨b, by omega⟩ := by
  simp [reflectCell]

theorem reflectCell_middle {b : ℕ} {i : Fin (b + 2)} (hi : i.val < b) :
    reflectCell b i = i := by
  unfold reflectCell
  have h1 : i.val ≠ b := by omega
  have h2 : i.val ≠ b + 1 := by omega
  simp [h1, h2]

/-- Bundled level-`ℓ` reflection involution on $V_\ell$ together with endpoint swap proofs. -/
structure ReflectVertexData (b ℓ : ℕ) where
  /-- Vertex reflection `V_ℓ → V_ℓ`. -/
  toFun : BDVertex b ℓ → BDVertex b ℓ
  /-- Sends `q₁` to `q₂`. -/
  map_q1 : toFun (q1Vertex b ℓ) = q2Vertex b ℓ
  /-- Sends `q₂` to `q₁`. -/
  map_q2 : toFun (q2Vertex b ℓ) = q1Vertex b ℓ

/-- Inductive construction of `ReflectVertexData b ℓ`. -/
def reflectVertexData (b : ℕ) : (ℓ : ℕ) → ReflectVertexData b ℓ
  | 0 =>
      { toFun := fun v ↦ if v = q1Vertex b 0 then q2Vertex b 0 else q1Vertex b 0
        map_q1 := by simp
        map_q2 := by simp [(q1Vertex_ne_q2Vertex b 0).symm] }
  | ℓ + 1 =>
      let prev := reflectVertexData b ℓ
      { toFun := fun v ↦
          Quotient.liftOn v
            (fun p ↦ cellMap b ℓ (reflectCell b p.1) (prev.toFun p.2))
            (by
              intro x y h
              have hswapL : ∀ z : Fin (b + 2) × BDVertex b ℓ,
                  IsLeftInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) z →
                  IsRightInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ)
                    (reflectCell b z.1, prev.toFun z.2) := by
                rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · right
                  have hi : z.1 = ⟨b, by omega⟩ := Fin.ext h1
                  rw [hi, reflectCell_left, h2, prev.map_q2]
                  exact ⟨rfl, rfl⟩
                · left
                  rw [reflectCell_middle h1, h2, prev.map_q1]
                  exact ⟨h1, rfl⟩
              have hswapR : ∀ z : Fin (b + 2) × BDVertex b ℓ,
                  IsRightInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) z →
                  IsLeftInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ)
                    (reflectCell b z.1, prev.toFun z.2) := by
                rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · right
                  rw [reflectCell_middle h1, h2, prev.map_q2]
                  exact ⟨h1, rfl⟩
                · left
                  have hi : z.1 = ⟨b + 1, by omega⟩ := Fin.ext h1
                  rw [hi, reflectCell_right, h2, prev.map_q1]
                  exact ⟨rfl, rfl⟩
              rcases h with rfl | ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
              · rfl
              · exact Quotient.sound (Or.inr (Or.inr ⟨hswapL x hxL, hswapL y hyL⟩))
              · exact Quotient.sound (Or.inr (Or.inl ⟨hswapR x hxR, hswapR y hyR⟩)))
        map_q1 := by
          change cellMap b ℓ (reflectCell b ⟨b, by omega⟩) (prev.toFun (q1Vertex b ℓ)) =
            q2Vertex b (ℓ + 1)
          rw [reflectCell_left, prev.map_q1, cellMap_right_q2]
        map_q2 := by
          change cellMap b ℓ (reflectCell b ⟨b + 1, by omega⟩) (prev.toFun (q2Vertex b ℓ)) =
            q1Vertex b (ℓ + 1)
          rw [reflectCell_right, prev.map_q2, cellMap_left_q1] }

/-- Reflection involution on $V_\ell$ swapping $q_1 \leftrightarrow q_2$. -/
def reflectVertex (b ℓ : ℕ) : BDVertex b ℓ → BDVertex b ℓ :=
  (reflectVertexData b ℓ).toFun

@[simp]
theorem reflectVertex_q1 (b ℓ : ℕ) : reflectVertex b ℓ (q1Vertex b ℓ) = q2Vertex b ℓ :=
  (reflectVertexData b ℓ).map_q1

@[simp]
theorem reflectVertex_q2 (b ℓ : ℕ) : reflectVertex b ℓ (q2Vertex b ℓ) = q1Vertex b ℓ :=
  (reflectVertexData b ℓ).map_q2

theorem reflectVertex_cellMap (b ℓ : ℕ) (i : Fin (b + 2)) (v : BDVertex b ℓ) :
    reflectVertex b (ℓ + 1) (cellMap b ℓ i v) =
      cellMap b ℓ (reflectCell b i) (reflectVertex b ℓ v) :=
  rfl

theorem reflectVertex_involutive (b : ℕ) : (ℓ : ℕ) → Function.Involutive (reflectVertex b ℓ)
  | 0, v => by
      dsimp [BDVertex, bdLevel, bdLevelZero] at v
      rcases v with ⟨_ | _ | _, hv⟩
      · rw [show (⟨0, hv⟩ : BDVertex b 0) = q1Vertex b 0 from rfl,
          reflectVertex_q1, reflectVertex_q2]
      · rw [show (⟨1, hv⟩ : BDVertex b 0) = q2Vertex b 0 from rfl,
          reflectVertex_q2, reflectVertex_q1]
      · omega
  | k + 1, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change cellMap b k (reflectCell b (reflectCell b i))
        (reflectVertex b k (reflectVertex b k z)) = cellMap b k i z
      rw [reflectCell_involutive, reflectVertex_involutive b k]

theorem reflectVertex_embedStep (b : ℕ) : (ℓ : ℕ) → (v : BDVertex b ℓ) →
    reflectVertex b (ℓ + 1) (embedStep b ℓ v) = embedStep b ℓ (reflectVertex b ℓ v)
  | 0, v => by
      dsimp [BDVertex, bdLevel, bdLevelZero] at v
      rcases v with ⟨_ | _ | _, hv⟩
      · rw [show (⟨0, hv⟩ : BDVertex b 0) = q1Vertex b 0 from rfl,
          embedStep_q1Vertex, reflectVertex_q1, reflectVertex_q1, embedStep_q2Vertex]
      · rw [show (⟨1, hv⟩ : BDVertex b 0) = q2Vertex b 0 from rfl,
          embedStep_q2Vertex, reflectVertex_q2, reflectVertex_q2, embedStep_q1Vertex]
      · omega
  | k + 1, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change cellMap b (k + 1) (reflectCell b i)
        (reflectVertex b (k + 1) (embedStep b k z)) =
        cellMap b (k + 1) (reflectCell b i) (embedStep b k (reflectVertex b k z))
      rw [reflectVertex_embedStep b k]

theorem reflectVertex_embedLe (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (v : BDVertex b ℓ₁) :
    reflectVertex b ℓ₂ (embedLe b ℓ₁ ℓ₂ h v) = embedLe b ℓ₁ ℓ₂ h (reflectVertex b ℓ₁ v) := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [embedLe_succ_right b ℓ₁ k hk h, embedLe_succ_right b ℓ₁ k hk h,
          reflectVertex_embedStep, ih hk]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

/-- Reflection involution on the direct-limit vertex set $V_*$. -/
def reflectStar (b : ℕ) : BDVertexStar b → BDVertexStar b :=
  Quotient.lift (fun p ↦ toVertexStar b p.1 (reflectVertex b p.1 p.2))
    (by
      rintro ⟨ℓ₁, v₁⟩ ⟨ℓ₂, v₂⟩ ⟨m, h1, h2, heq⟩
      exact Quotient.sound ⟨m, h1, h2, by
        rw [← reflectVertex_embedLe, heq, reflectVertex_embedLe]⟩)

theorem reflectStar_toVertexStar (b ℓ : ℕ) (v : BDVertex b ℓ) :
    reflectStar b (toVertexStar b ℓ v) = toVertexStar b ℓ (reflectVertex b ℓ v) :=
  rfl

theorem reflectStar_involutive (b : ℕ) : Function.Involutive (reflectStar b) := by
  intro p
  refine Quotient.inductionOn p fun ⟨ℓ, v⟩ ↦ ?_
  change toVertexStar b ℓ (reflectVertex b ℓ (reflectVertex b ℓ v)) = toVertexStar b ℓ v
  rw [reflectVertex_involutive]

theorem graphEnergyLevel_reflectVertex {b : ℕ} (hb : 1 ≤ b) :
    (ℓ : ℕ) → (f : BDVertex b ℓ → ℝ) →
      graphEnergyLevel b ℓ (f ∘ reflectVertex b ℓ) = graphEnergyLevel b ℓ f
  | 0, f => by
      rw [graphEnergyLevel_zero, graphEnergyLevel_zero]
      simp only [Function.comp_apply, reflectVertex_q1, reflectVertex_q2]
      ring
  | k + 1, f => by
      rw [graphEnergyLevel_succ hb k, graphEnergyLevel_succ hb k]
      congr 1
      refine Fintype.sum_equiv (Equiv.ofBijective (reflectCell b)
        (reflectCell_involutive b).bijective)
        (fun i ↦ graphEnergyLevel b k ((f ∘ reflectVertex b (k + 1)) ∘ cellMap b k i))
        (fun i ↦ graphEnergyLevel b k (f ∘ cellMap b k i))
        fun i ↦ ?_
      have hcomp : ((f ∘ reflectVertex b (k + 1)) ∘ cellMap b k i) =
          (f ∘ cellMap b k (reflectCell b i)) ∘ reflectVertex b k := by
        ext z
        rfl
      rw [hcomp, graphEnergyLevel_reflectVertex hb k]
      rfl

theorem graphEnergy_reflectStar {b : ℕ} (hb : 1 ≤ b) (f : BDVertexStar b → ℝ) :
    graphEnergy b (f ∘ reflectStar b) = graphEnergy b f := by
  rw [graphEnergy_def, graphEnergy_def]
  simp only [energySeq_def]
  congr 1
  ext ℓ
  exact graphEnergyLevel_reflectVertex hb ℓ (fun v ↦ f (toVertexStar b ℓ v))

theorem resistanceDist_reflectStar {b : ℕ} (hb : 1 ≤ b) (p q : BDVertexStar b) :
    resistanceDist b (reflectStar b p) (reflectStar b q) = resistanceDist b p q := by
  by_cases hpq : p = q
  · rw [hpq, resistanceDist_self, resistanceDist_self]
  · have hneq : reflectStar b p ≠ reflectStar b q :=
      fun h ↦ hpq ((reflectStar_involutive b).injective h)
    have heseq : ∀ f : BDVertexStar b → ℝ,
        energySeq b (f ∘ reflectStar b) = energySeq b f := fun f ↦
      funext fun ℓ ↦ graphEnergyLevel_reflectVertex hb ℓ (fun v ↦ f (toVertexStar b ℓ v))
    rw [resistanceDist_def, resistanceDist_def, resistanceSet_def, resistanceSet_def]
    classical
    simp only [hneq, hpq, hb, ↓reduceIte]
    congr 1
    apply Set.ext
    intro d
    constructor
    · rintro ⟨f, hf, hpos, hval⟩
      refine ⟨f ∘ reflectStar b, ?_, ?_, ?_⟩
      · change BddAbove (Set.range (energySeq b (f ∘ reflectStar b)))
        rw [heseq f]
        exact hf
      · rw [graphEnergy_reflectStar hb f]
        exact hpos
      · rw [graphEnergy_reflectStar hb f]
        exact hval
    · rintro ⟨f, hf, hpos, hval⟩
      refine ⟨f ∘ reflectStar b, ?_, ?_, ?_⟩
      · change BddAbove (Set.range (energySeq b (f ∘ reflectStar b)))
        rw [heseq f]
        exact hf
      · rw [graphEnergy_reflectStar hb f]
        exact hpos
      · simp only [Function.comp_apply, reflectStar_involutive b p, reflectStar_involutive b q,
          graphEnergy_reflectStar hb f]
        exact hval

theorem reflectStar_isometry {b : ℕ} (hb : 1 ≤ b) : Isometry (reflectStar b) :=
  Isometry.of_dist_eq fun p q ↦ resistanceDist_reflectStar hb p q

/-- Reflection isometry $\rho_b : K_b \to K_b$ swapping $q_1 \leftrightarrow q_2$. -/
def reflectFractal (b : ℕ) : BubbleDiamondFractal b → BubbleDiamondFractal b :=
  UniformSpace.Completion.map (reflectStar b)

theorem reflectFractal_coe {b : ℕ} (hb : 1 ≤ b) (p : BDVertexStar b) :
    reflectFractal b (p : BubbleDiamondFractal b) =
      (reflectStar b p : BubbleDiamondFractal b) :=
  UniformSpace.Completion.map_coe (reflectStar_isometry hb).uniformContinuous p

private theorem reflectFractal_dist_coe {b : ℕ} (hb : 1 ≤ b) (p : BDVertexStar b)
    (y : BubbleDiamondFractal b) :
    dist (reflectFractal b (p : BubbleDiamondFractal b)) (reflectFractal b y) =
      dist (p : BubbleDiamondFractal b) y := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcontL : Continuous (fun w : BubbleDiamondFractal b ↦
      dist (reflectFractal b (p : BubbleDiamondFractal b)) (reflectFractal b w)) :=
    continuous_const.dist UniformSpace.Completion.continuous_map
  have hcontR : Continuous (fun w : BubbleDiamondFractal b ↦
      dist (p : BubbleDiamondFractal b) w) :=
    continuous_const.dist continuous_id
  refine congrFun (hdense.equalizer hcontL hcontR (funext fun q ↦ ?_)) y
  dsimp only [Function.comp_apply]
  rw [reflectFractal_coe hb p, reflectFractal_coe hb q,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact resistanceDist_reflectStar hb p q

theorem reflectFractal_isometry {b : ℕ} (hb : 1 ≤ b) : Isometry (reflectFractal b) := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hcontL : Continuous (fun z : BubbleDiamondFractal b ↦
      dist (reflectFractal b z) (reflectFractal b y)) :=
    (UniformSpace.Completion.continuous_map).dist continuous_const
  have hcontR : Continuous (fun z : BubbleDiamondFractal b ↦ dist z y) :=
    continuous_id.dist continuous_const
  exact congrFun (hdense.equalizer hcontL hcontR
    (funext fun p ↦ reflectFractal_dist_coe hb p y)) x

theorem reflectFractal_involutive {b : ℕ} (hb : 1 ≤ b) :
    Function.Involutive (reflectFractal b) := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  intro x
  refine congrFun (hdense.equalizer
    ((UniformSpace.Completion.continuous_map).comp UniformSpace.Completion.continuous_map)
    continuous_id (funext fun p ↦ ?_)) x
  dsimp only [Function.comp_apply, id_eq]
  change reflectFractal b (reflectFractal b (p : BubbleDiamondFractal b)) =
    (p : BubbleDiamondFractal b)
  rw [reflectFractal_coe hb p, reflectFractal_coe hb (reflectStar b p),
    reflectStar_involutive]

theorem reflectFractal_cellMap {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    (x : BubbleDiamondFractal b) :
    reflectFractal b (fractalCellMap b i x) =
      fractalCellMap b (reflectCell b i) (reflectFractal b x) := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  refine congrFun (hdense.equalizer
    ((reflectFractal_isometry hb).continuous.comp (fractalCellMap_lipschitz hb i).continuous)
    ((fractalCellMap_lipschitz hb (reflectCell b i)).continuous.comp
      (reflectFractal_isometry hb).continuous) (funext fun p ↦ ?_)) x
  dsimp only [Function.comp_apply]
  rw [fractalCellMap_coe hb, reflectFractal_coe hb, reflectFractal_coe hb,
    fractalCellMap_coe hb]
  refine Quotient.inductionOn p fun ⟨ℓ, v⟩ ↦ rfl

theorem reflectFractal_q1 {b : ℕ} (hb : 1 ≤ b) :
    reflectFractal b (q1Fractal b) = q2Fractal b := by
  change reflectFractal b (q1Star b : BubbleDiamondFractal b) = (q2Star b : BubbleDiamondFractal b)
  rw [reflectFractal_coe hb]
  rfl

private theorem cellHarmonicExt_reflectVertex (b : ℕ) :
    (k : ℕ) → ∀ (g : BDVertex b k → ℝ) (i : Fin (b + 2)) (z : BDVertex b k),
      cellHarmonicExt b k (g ∘ reflectVertex b k) (cellMap b k i z) =
        cellHarmonicExt b k g (cellMap b k (reflectCell b i) (reflectVertex b k z))
  | 0, g, i, z => by
      change (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
              w.1 * g (reflectVertex b 0 (q1Vertex b 0)) +
              w.2 * g (reflectVertex b 0 (q2Vertex b 0))) =
        (let w := if reflectVertex b 0 z = q1Vertex b 0 then cellLeftWeight b (reflectCell b i)
                  else cellRightWeight b (reflectCell b i)
         w.1 * g (q1Vertex b 0) + w.2 * g (q2Vertex b 0))
      simp only [reflectVertex_q1, reflectVertex_q2]
      fin_cases z
      · change (let w := if q1Vertex b 0 = q1Vertex b 0 then cellLeftWeight b i
                  else cellRightWeight b i
                w.1 * g (q2Vertex b 0) + w.2 * g (q1Vertex b 0)) =
          (let w := if reflectVertex b 0 (q1Vertex b 0) = q1Vertex b 0
                    then cellLeftWeight b (reflectCell b i) else cellRightWeight b (reflectCell b i)
           w.1 * g (q1Vertex b 0) + w.2 * g (q2Vertex b 0))
        rw [reflectVertex_q1]
        simp only [↓reduceIte, (q1Vertex_ne_q2Vertex b 0).symm]
        rw [cellLeftWeight_def, cellRightWeight_def]
        unfold reflectCell
        by_cases hbi : i.val = b
        · simp [hbi]
        · by_cases hbi2 : i.val = b + 1
          · simp [hbi2]; ring
          · simp [hbi, hbi2]; ring
      · change (let w := if q2Vertex b 0 = q1Vertex b 0 then cellLeftWeight b i
                  else cellRightWeight b i
                w.1 * g (q2Vertex b 0) + w.2 * g (q1Vertex b 0)) =
          (let w := if reflectVertex b 0 (q2Vertex b 0) = q1Vertex b 0
                    then cellLeftWeight b (reflectCell b i) else cellRightWeight b (reflectCell b i)
           w.1 * g (q1Vertex b 0) + w.2 * g (q2Vertex b 0))
        rw [reflectVertex_q2]
        simp only [↓reduceIte, (q1Vertex_ne_q2Vertex b 0).symm]
        rw [cellLeftWeight_def, cellRightWeight_def]
        unfold reflectCell
        by_cases hbi : i.val = b
        · simp [hbi]; ring
        · by_cases hbi2 : i.val = b + 1
          · simp [hbi2]
          · simp [hbi, hbi2]; ring
  | m + 1, g, i, z => by
      refine Quotient.inductionOn z fun ⟨j, w⟩ ↦ ?_
      change cellHarmonicExt b (m + 1) (g ∘ reflectVertex b (m + 1))
          (cellMap b (m + 1) i (cellMap b m j w)) =
        cellHarmonicExt b (m + 1) g
          (cellMap b (m + 1) (reflectCell b i)
            (reflectVertex b (m + 1) (cellMap b m j w)))
      rw [cellHarmonicExt_cellMap, reflectVertex_cellMap, cellHarmonicExt_cellMap]
      have hcomp :
          ((g ∘ reflectVertex b (m + 1)) ∘ cellMap b m i) =
            (g ∘ cellMap b m (reflectCell b i)) ∘ reflectVertex b m := by
        ext u
        rfl
      rw [hcomp, cellHarmonicExt_reflectVertex b m]

/-- Reflection symmetry between the two fundamental harmonic basis functions:
$f_{02}(p) = f_{01}(\rho_b(p))$. -/
theorem harmonicBasis02_eq_reflect {b : ℕ} (hb : 1 ≤ b) (p : BubbleDiamondFractal b) :
    harmonicBasis02 b p = harmonicBasis01 b (reflectFractal b p) := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcontR : Continuous (fun z ↦ harmonicBasis01 b (reflectFractal b z)) :=
    (tentFunction_continuous b 0 _).comp (reflectFractal_isometry hb).continuous
  have heq : harmonicBasis02 b = fun z ↦ harmonicBasis01 b (reflectFractal b z) := by
    refine hdense.equalizer (tentFunction_continuous b 0 _) hcontR (funext fun q ↦ ?_)
    refine Quotient.inductionOn q fun ⟨ℓ, v⟩ ↦ ?_
    dsimp only [Function.comp_apply]
    change harmonicBasis02 b (toVertexStar b ℓ v : BubbleDiamondFractal b) =
      harmonicBasis01 b (reflectFractal b (toVertexStar b ℓ v : BubbleDiamondFractal b))
    rw [reflectFractal_coe hb, reflectStar_toVertexStar]
    rw [harmonicBasis02_def, harmonicBasis01_def, tentFunction_def, tentFunction_def]
    rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have h1 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) v
    have h2 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) (reflectVertex b ℓ v)
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    have hsym : ∀ (k : ℕ) (hk : 0 ≤ k) (u : BDVertex b k),
        harmonicExtLe b 0 k hk (fun y ↦ if y = q2Vertex b 0 then 1 else 0) u =
          harmonicExtLe b 0 k hk (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
            (reflectVertex b k u) := by
      intro k hk
      induction k with
      | zero =>
          intro u
          simp only [harmonicExtLe_refl]
          fin_cases u
          · change (if q1Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0) =
              if reflectVertex b 0 (q1Vertex b 0) = q1Vertex b 0 then 1 else 0
            rw [reflectVertex_q1]
            simp only [↓reduceIte, q1Vertex_ne_q2Vertex b 0, (q1Vertex_ne_q2Vertex b 0).symm]
          · change (if q2Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0) =
              if reflectVertex b 0 (q2Vertex b 0) = q1Vertex b 0 then 1 else 0
            rw [reflectVertex_q2]
            simp only [↓reduceIte]
      | succ k ih =>
          intro u
          rw [harmonicExtLe_succ_right b 0 k (Nat.zero_le k) hk,
            harmonicExtLe_succ_right b 0 k (Nat.zero_le k) hk]
          refine Quotient.inductionOn u fun ⟨i, z⟩ ↦ ?_
          change cellHarmonicExt b k _ (cellMap b k i z) =
            cellHarmonicExt b k _ (reflectVertex b (k + 1) (cellMap b k i z))
          rw [reflectVertex_cellMap]
          have hfn :
              harmonicExtLe b 0 k (Nat.zero_le k) (fun y ↦ if y = q2Vertex b 0 then 1 else 0) =
              harmonicExtLe b 0 k (Nat.zero_le k) (fun y ↦ if y = q1Vertex b 0 then 1 else 0) ∘
                reflectVertex b k :=
            funext (ih (Nat.zero_le k))
          rw [hfn, cellHarmonicExt_reflectVertex]
    exact hsym ℓ (Nat.zero_le ℓ) v
  exact congrFun heq p

/-- Invariance of the self-similar measure $\mu$ under the reflection isometry $\rho_b$. -/
theorem selfSimilarMeasure_map_reflect {b : ℕ} (hb : 1 ≤ b) :
    Measure.map (reflectFractal b) (selfSimilarMeasure b) = selfSimilarMeasure b := by
  let ρΩ : (ℕ → Fin (b + 2)) → (ℕ → Fin (b + 2)) := fun ω n ↦ reflectCell b (ω n)
  have hρΩ_meas : Measurable ρΩ :=
    measurable_pi_iff.mpr fun n ↦
      (measurable_of_finite (reflectCell b)).comp (measurable_pi_apply n)
  have hsym_inv : Measure.map ρΩ (symbolicMeasure b) = symbolicMeasure b := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply hρΩ_meas (.pi s.countable_toSet fun _ _ ↦ ht _)]
    have hpre : ρΩ ⁻¹' ((s : Set ℕ).pi t) =
        (s : Set ℕ).pi (fun n ↦ (reflectCell b) ⁻¹' t n) := by
      ext ω
      simp [ρΩ]
    rw [hpre, symbolicMeasure_def]
    rw [Measure.infinitePi_pi (t := fun n ↦ reflectCell b ⁻¹' t n) _
      (fun n _ ↦ measurable_of_finite (reflectCell b) (ht n))]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hpmf_inv : (cellUniformPMF b).map (reflectCell b) = cellUniformPMF b := by
      ext j
      rw [PMF.map_apply]
      have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ j = reflectCell b i)).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨reflectCell b j, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rw [h, reflectCell_involutive]
        · rintro rfl
          rw [reflectCell_involutive]
      have hconst : ∀ i : Fin (b + 2), cellUniformPMF b i = ((↑(b + 2) : ENNReal))⁻¹ :=
        fun i ↦ PMF.ofFintype_apply _ i
      simp only [hconst, tsum_fintype, ← Finset.sum_filter, Finset.sum_const, hcard, one_nsmul]
    have hcell_inv : Measure.map (reflectCell b) (cellUniformPMF b).toMeasure =
        (cellUniformPMF b).toMeasure := by
      rw [PMF.toMeasure_map (reflectCell b) (cellUniformPMF b)
        (measurable_of_finite (reflectCell b)), hpmf_inv]
    calc
      (cellUniformPMF b).toMeasure ((reflectCell b) ⁻¹' t n) =
          Measure.map (reflectCell b) (cellUniformPMF b).toMeasure (t n) :=
        (Measure.map_apply (measurable_of_finite (reflectCell b)) (ht n)).symm
      _ = (cellUniformPMF b).toMeasure (t n) := by rw [hcell_inv]
  have hcomm : reflectFractal b ∘ codingMap b = codingMap b ∘ ρΩ := by
    ext ω
    dsimp only [Function.comp_apply, ρΩ]
    have h1 : Tendsto (fun m ↦ reflectFractal b (codingApprox b ω m)) atTop
        (𝓝 (reflectFractal b (codingMap b ω))) :=
      ((reflectFractal_isometry hb).continuous.tendsto _).comp (tendsto_codingApprox hb ω)
    have h2 : Tendsto (fun m ↦ codingApprox b (fun n ↦ reflectCell b (ω n)) m) atTop
        (𝓝 (codingMap b (fun n ↦ reflectCell b (ω n)))) :=
      tendsto_codingApprox hb _
    have happ : ∀ m : ℕ, ∀ ω' : ℕ → Fin (b + 2),
        reflectFractal b (codingApprox b ω' m) =
          wordMap b (List.ofFn (fun k : Fin m ↦ reflectCell b (ω' k))) (q2Fractal b) := by
      intro m
      induction m with
      | zero => intro _; exact reflectFractal_q1 hb
      | succ k ih =>
          intro ω'
          rw [codingApprox_def, List.ofFn_succ, List.ofFn_succ, wordMap_cons, wordMap_cons,
            reflectFractal_cellMap hb]
          change fractalCellMap b (reflectCell b (ω' 0))
            (reflectFractal b (codingApprox b (fun n ↦ ω' (n + 1)) k)) = _
          rw [ih (fun n ↦ ω' (n + 1))]
          rfl
    simp_rw [happ] at h1
    have hdist0 : Tendsto (fun m ↦ dist
        (wordMap b (List.ofFn (fun k : Fin m ↦ reflectCell b (ω k))) (q2Fractal b))
        (codingApprox b (fun n ↦ reflectCell b (ω n)) m)) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun m ↦ (renormConst b) ^ m * dist (q2Fractal b) (q1Fractal b))
        (fun _ ↦ dist_nonneg) (fun m ↦ ?_) ?_
      · rw [codingApprox_def]
        have hlip := (wordMap_lipschitz hb
          (List.ofFn (fun k : Fin m ↦ reflectCell b (ω k)))).dist_le_mul
          (q2Fractal b) (q1Fractal b)
        rw [List.length_ofFn] at hlip
        exact hlip
      · have hr_nonneg : 0 ≤ renormConst b := (renormConst_pos hb).le
        have hr_lt : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul
          (tendsto_const_nhds (x := dist (q2Fractal b) (q1Fractal b)))
    have h1' : Tendsto (fun m ↦ codingApprox b (fun n ↦ reflectCell b (ω n)) m) atTop
        (𝓝 (reflectFractal b (codingMap b ω))) :=
      h1.congr_dist (by simpa [dist_comm] using hdist0)
    exact tendsto_nhds_unique h1' h2
  calc
    Measure.map (reflectFractal b) (selfSimilarMeasure b) =
        Measure.map (reflectFractal b ∘ codingMap b) (symbolicMeasure b) := by
      rw [selfSimilarMeasure_def,
        Measure.map_map (reflectFractal_isometry hb).continuous.measurable
          (continuous_codingMap hb).measurable]
    _ = Measure.map (codingMap b ∘ ρΩ) (symbolicMeasure b) := by rw [hcomm]
    _ = Measure.map (codingMap b) (Measure.map ρΩ (symbolicMeasure b)) := by
      rw [← Measure.map_map (continuous_codingMap hb).measurable hρΩ_meas]
    _ = selfSimilarMeasure b := by rw [hsym_inv, selfSimilarMeasure_def]

private theorem integrable_harmonicBasis01 {b : ℕ} (hb : 1 ≤ b) :
    Integrable (harmonicBasis01 b) (selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  exact (tentFunction_continuous b 0 _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integrable_harmonicBasis02 {b : ℕ} (hb : 1 ≤ b) :
    Integrable (harmonicBasis02 b) (selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  exact (tentFunction_continuous b 0 _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Fundamental harmonic integral $\int_{K_b} f_{01}\,d\mu = 1/2$. -/
theorem integral_harmonicBasis01 {b : ℕ} (hb : 1 ≤ b) :
    ∫ x, harmonicBasis01 b x ∂(selfSimilarMeasure b) = 1 / 2 := by
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hint1 := integrable_harmonicBasis01 hb
  have hint2 := integrable_harmonicBasis02 hb
  have heq_int : ∫ x, harmonicBasis02 b x ∂(selfSimilarMeasure b) =
      ∫ x, harmonicBasis01 b x ∂(selfSimilarMeasure b) := by
    calc
      ∫ x, harmonicBasis02 b x ∂(selfSimilarMeasure b) =
          ∫ x, harmonicBasis01 b (reflectFractal b x) ∂(selfSimilarMeasure b) := by
        simp_rw [harmonicBasis02_eq_reflect hb]
      _ = ∫ y, harmonicBasis01 b y ∂(Measure.map (reflectFractal b) (selfSimilarMeasure b)) := by
        refine (integral_map (reflectFractal_isometry hb).continuous.measurable.aemeasurable
          ?_).symm
        rw [selfSimilarMeasure_map_reflect hb]
        exact hint1.aestronglyMeasurable
      _ = ∫ y, harmonicBasis01 b y ∂(selfSimilarMeasure b) := by
        rw [selfSimilarMeasure_map_reflect hb]
  have hsum : ∫ x, (harmonicBasis01 b x + harmonicBasis02 b x) ∂(selfSimilarMeasure b) = 1 := by
    simp_rw [harmonicBasis01_add_02 hb]
    simp
  rw [integral_add hint1 hint2, heq_int] at hsum
  linarith

/-- Fundamental harmonic integral $\int_{K_b} f_{02}\,d\mu = 1/2$. -/
theorem integral_harmonicBasis02 {b : ℕ} (hb : 1 ≤ b) :
    ∫ x, harmonicBasis02 b x ∂(selfSimilarMeasure b) = 1 / 2 := by
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hint1 := integrable_harmonicBasis01 hb
  have hint2 := integrable_harmonicBasis02 hb
  have hsum : ∫ x, (harmonicBasis01 b x + harmonicBasis02 b x) ∂(selfSimilarMeasure b) = 1 := by
    simp_rw [harmonicBasis01_add_02 hb]
    simp
  rw [integral_add hint1 hint2, integral_harmonicBasis01 hb] at hsum
  linarith

/-- Word of length $m$ encoding an $m$-cell $e \in E_m$. -/
def edgeWord (b : ℕ) : (m : ℕ) → BDEdge b m → List (Fin (b + 2))
  | 0, _ => []
  | _ + 1, (i, e) => i :: edgeWord b _ e

theorem wordMapStar_edgeWord_q1 (b : ℕ) : (m : ℕ) → (e : BDEdge b m) →
    wordMapStar b (edgeWord b m e) (q1Star b) = toVertexStar b m (bdSrc b m e)
  | 0, _ => rfl
  | k + 1, (i, e) => by
      change cellMapStar b i (wordMapStar b (edgeWord b k e) (q1Star b)) =
        toVertexStar b (k + 1) (cellMap b k i (bdSrc b k e))
      rw [wordMapStar_edgeWord_q1 b k e, cellMapStar_toVertexStar]

theorem wordMapStar_edgeWord_q2 (b : ℕ) : (m : ℕ) → (e : BDEdge b m) →
    wordMapStar b (edgeWord b m e) (q2Star b) = toVertexStar b m (bdDst b m e)
  | 0, _ => rfl
  | k + 1, (i, e) => by
      change cellMapStar b i (wordMapStar b (edgeWord b k e) (q2Star b)) =
        toVertexStar b (k + 1) (cellMap b k i (bdDst b k e))
      rw [wordMapStar_edgeWord_q2 b k e, cellMapStar_toVertexStar]

/-- Equivalence between level-$m$ cells $E_m$ and length-$m$ words $\mathrm{Fin} m \to
\mathrm{Fin}(b + 2)$. -/
def edgeFunEquiv (b : ℕ) : (m : ℕ) → BDEdge b m ≃ (Fin m → Fin (b + 2))
  | 0 =>
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ ()
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun f ↦ by ext i; exact Fin.elim0 i }
  | k + 1 =>
      ((Equiv.refl (Fin (b + 2))).prodCongr (edgeFunEquiv b k)).trans
        (Fin.consEquiv fun _ : Fin (k + 1) ↦ Fin (b + 2))

theorem edgeWord_eq_ofFn (b : ℕ) : (m : ℕ) → (e : BDEdge b m) →
    edgeWord b m e = List.ofFn (edgeFunEquiv b m e)
  | 0, _ => rfl
  | k + 1, (i, e) => by
      change i :: edgeWord b k e = List.ofFn (Fin.cons i (edgeFunEquiv b k e))
      rw [List.ofFn_succ, edgeWord_eq_ofFn b k e]
      rfl

/-- Homogeneity of one-step harmonic extension. -/
theorem cellHarmonicExt_smul (b : ℕ) :
    (ℓ : ℕ) → ∀ (c : ℝ) (f : BDVertex b ℓ → ℝ) (v : BDVertex b (ℓ + 1)),
      cellHarmonicExt b ℓ (fun x ↦ c * f x) v = c * cellHarmonicExt b ℓ f v
  | 0, c, f, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change (let wt := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
              wt.1 * (c * f (q1Vertex b 0)) + wt.2 * (c * f (q2Vertex b 0))) =
        c * (let wt := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
             wt.1 * f (q1Vertex b 0) + wt.2 * f (q2Vertex b 0))
      dsimp only
      ring
  | k + 1, c, f, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change cellHarmonicExt b k (fun x ↦ c * f (cellMap b k i x)) z =
        c * cellHarmonicExt b k (f ∘ cellMap b k i) z
      exact cellHarmonicExt_smul b k c (f ∘ cellMap b k i) z

/-- Pullback of a level-$m$ harmonic extension along an $m$-cell $e \in E_m$: on the cell
$\overline{F}_e(K_b)$, any $m$-harmonic function $h$ coincides with the affine combination
$h(e_-) f_{01} + h(e_+) f_{02}$ of its endpoint values. -/
theorem harmonicExtStar_wordMap {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (f : BDVertex b m → ℝ)
    (e : BDEdge b m) (p : BubbleDiamondFractal b) :
    extendFractal b (harmonicExtStar b m f) (wordMap b (edgeWord b m e) p) =
      f (bdSrc b m e) * harmonicBasis01 b p + f (bdDst b m e) * harmonicBasis02 b p := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcontL : Continuous (fun z ↦
      extendFractal b (harmonicExtStar b m f) (wordMap b (edgeWord b m e) z)) :=
    (continuous_extendFractal b _).comp (wordMap_lipschitz hb _).continuous
  have hcontR : Continuous (fun z ↦
      f (bdSrc b m e) * harmonicBasis01 b z + f (bdDst b m e) * harmonicBasis02 b z) :=
    (continuous_const.mul (tentFunction_continuous b 0 _)).add
      (continuous_const.mul (tentFunction_continuous b 0 _))
  refine congrFun (hdense.equalizer hcontL hcontR (funext fun q ↦ ?_)) p
  refine Quotient.inductionOn q fun ⟨ℓ, v⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [wordMap_coe hb]
  rw [harmonicBasis01_def, harmonicBasis02_def, tentFunction_def, tentFunction_def]
  rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m f).1,
    extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1,
    extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
  have hlift : ∀ (k : ℕ) (d : BDEdge b k) (g : BDVertex b k → ℝ),
      harmonicExtStar b k g (wordMapStar b (edgeWord b k d) (toVertexStar b ℓ v)) =
        g (bdSrc b k d) * harmonicExtStar b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
            (toVertexStar b ℓ v) +
          g (bdDst b k d) * harmonicExtStar b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
            (toVertexStar b ℓ v) := by
    intro k
    induction k with
    | zero =>
        intro d g
        have hcomp1 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ) g) v
        have hcomp2 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
          (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) v
        have hcomp3 := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ)
          (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) v
        dsimp only [Function.comp_apply] at hcomp1 hcomp2 hcomp3
        change harmonicExtStar b 0 g (toVertexStar b ℓ v) = _
        rw [hcomp1, hcomp2, hcomp3]
        have hlin : ∀ (r : ℕ) (hr : 0 ≤ r) (w : BDVertex b r),
            harmonicExtLe b 0 r hr g w =
              g (q1Vertex b 0) * harmonicExtLe b 0 r hr
                  (fun y ↦ if y = q1Vertex b 0 then 1 else 0) w +
                g (q2Vertex b 0) * harmonicExtLe b 0 r hr
                  (fun y ↦ if y = q2Vertex b 0 then 1 else 0) w := by
          intro r hr
          induction r with
          | zero =>
              intro w
              simp only [harmonicExtLe_refl]
              fin_cases w
              · change g (q1Vertex b 0) =
                  g (q1Vertex b 0) * (if q1Vertex b 0 = q1Vertex b 0 then (1 : ℝ) else 0) +
                    g (q2Vertex b 0) * (if q1Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0)
                simp only [↓reduceIte, q1Vertex_ne_q2Vertex b 0, mul_one, mul_zero, add_zero]
              · change g (q2Vertex b 0) =
                  g (q1Vertex b 0) * (if q2Vertex b 0 = q1Vertex b 0 then (1 : ℝ) else 0) +
                    g (q2Vertex b 0) * (if q2Vertex b 0 = q2Vertex b 0 then (1 : ℝ) else 0)
                simp only [↓reduceIte, (q1Vertex_ne_q2Vertex b 0).symm, mul_zero, mul_one,
                  zero_add]
          | succ s ihs =>
              intro w
              rw [harmonicExtLe_succ_right b 0 s (Nat.zero_le s) hr,
                harmonicExtLe_succ_right b 0 s (Nat.zero_le s) hr,
                harmonicExtLe_succ_right b 0 s (Nat.zero_le s) hr]
              have hfn : harmonicExtLe b 0 s (Nat.zero_le s) g =
                  fun z ↦ g (q1Vertex b 0) * harmonicExtLe b 0 s (Nat.zero_le s)
                      (fun y ↦ if y = q1Vertex b 0 then 1 else 0) z +
                    g (q2Vertex b 0) * harmonicExtLe b 0 s (Nat.zero_le s)
                      (fun y ↦ if y = q2Vertex b 0 then 1 else 0) z :=
                funext (ihs (Nat.zero_le s))
              rw [hfn, cellHarmonicExt_add, cellHarmonicExt_smul, cellHarmonicExt_smul]
        exact hlin ℓ (Nat.zero_le ℓ) v
    | succ k ihk =>
        rintro ⟨i, d⟩ g
        change harmonicExtStar b (k + 1) g
          (cellMapStar b i (wordMapStar b (edgeWord b k d) (toVertexStar b ℓ v))) = _
        have hstep : harmonicExtStar b (k + 1) g (cellMapStar b i (wordMapStar b (edgeWord b k d)
            (toVertexStar b ℓ v))) =
          harmonicExtStar b k (g ∘ cellMap b k i)
            (wordMapStar b (edgeWord b k d) (toVertexStar b ℓ v)) := by
          generalize wordMapStar b (edgeWord b k d) (toVertexStar b ℓ v) = wstar
          refine Quotient.inductionOn wstar fun ⟨r, w⟩ ↦ ?_
          change harmonicExtStar b (k + 1) g (cellMapStar b i (toVertexStar b r w)) =
            harmonicExtStar b k (g ∘ cellMap b k i) (toVertexStar b r w)
          rw [cellMapStar_toVertexStar]
          obtain ⟨M, hM1, hM2⟩ := exists_ge_ge (k + 1) (r + 1)
          have hM1' : k ≤ M := by omega
          have hM2' : r ≤ M := by omega
          have h1 := congrFun (harmonicExtStar_toVertexStar_ge b (k + 1) (M + 1)
            (Nat.succ_le_succ hM1') g)
            (embedLe b (r + 1) (M + 1) (Nat.le_succ_of_le hM2) (cellMap b r i w))
          have h2 := congrFun (harmonicExtStar_toVertexStar_ge b k M hM1' (g ∘ cellMap b k i))
            (embedLe b r M hM2' w)
          dsimp only [Function.comp_apply] at h1 h2
          rw [toVertexStar_embedLe b (r + 1) (M + 1) (Nat.le_succ_of_le hM2)] at h1
          rw [toVertexStar_embedLe b r M hM2'] at h2
          rw [h1, h2, embedLe_cellMap b r M hM2' (Nat.le_succ_of_le hM2) i w]
          generalize embedLe b r M hM2' w = u
          clear h1 h2 hM2 hM2' w
          induction M with
          | zero => omega
          | succ s ihs =>
              by_cases hks : k + 1 ≤ s
              · have hks' : k ≤ s := by omega
                rw [harmonicExtLe_succ_right b (k + 1) (s + 1) hM1 (Nat.le_succ_of_le hM1),
                  harmonicExtLe_succ_right b k s hks' hM1',
                  cellHarmonicExt_cellMap,
                  show ((harmonicExtLe b (k + 1) (s + 1) hM1 g) ∘ cellMap b s i) =
                      harmonicExtLe b k s hks' (g ∘ cellMap b k i) from
                    funext (ihs hks hks')]
              · obtain rfl : k = s := by omega
                rw [harmonicExtLe_succ_right b (k + 1) (k + 1) (le_refl (k + 1))
                    (Nat.le_succ (k + 1)),
                  harmonicExtLe_refl, cellHarmonicExt_cellMap,
                  harmonicExtLe_succ_right b k k (le_refl k) (Nat.le_succ k),
                  harmonicExtLe_refl]
        rw [hstep, ihk d (g ∘ cellMap b k i)]
        rfl
  exact hlift m e f

/-- Total mass of any level-$m$ tent function $\psi_x^{(m)}$ in terms of the graph degree
$\deg_m(x)$: $\int_{K_b} \psi_x^{(m)}\,d\mu = \frac{\deg_m(x)}{2(b + 2)^m}$. -/
theorem integral_tentFunction_eq_deg {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m) :
    ∫ p, tentFunction b m x p ∂(selfSimilarMeasure b) =
      (bdDeg b m x : ℝ) / (2 * ((b : ℝ) + 2) ^ m) := by
  let φ : C(BubbleDiamondFractal b, ℝ) := ⟨tentFunction b m x, tentFunction_continuous b m x⟩
  have hword := selfSimilarMeasure_word_integral hb φ m
  dsimp [φ] at hword
  rw [hword]
  have hsum_eq :
      ∑ w : Fin m → Fin (b + 2),
        ∫ p, tentFunction b m x (wordMap b (List.ofFn w) p) ∂(selfSimilarMeasure b) =
      ∑ e : BDEdge b m,
        ∫ p, tentFunction b m x (wordMap b (edgeWord b m e) p) ∂(selfSimilarMeasure b) := by
    refine (Fintype.sum_equiv (edgeFunEquiv b m)
      (fun e ↦ ∫ p, tentFunction b m x (wordMap b (edgeWord b m e) p) ∂(selfSimilarMeasure b))
      (fun w ↦ ∫ p, tentFunction b m x (wordMap b (List.ofFn w) p) ∂(selfSimilarMeasure b))
      fun e ↦ ?_).symm
    rw [edgeWord_eq_ofFn]
  rw [hsum_eq]
  have hcell : ∀ e : BDEdge b m,
      ∫ p, tentFunction b m x (wordMap b (edgeWord b m e) p) ∂(selfSimilarMeasure b) =
        (1 / 2) * ((if bdSrc b m e = x then (1 : ℝ) else 0) +
          (if bdDst b m e = x then 1 else 0)) := by
    intro e
    rw [tentFunction_def]
    simp_rw [harmonicExtStar_wordMap hb m (fun y ↦ if y = x then 1 else 0) e]
    have hint1 := integrable_harmonicBasis01 hb
    have hint2 := integrable_harmonicBasis02 hb
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_harmonicBasis01 hb, integral_harmonicBasis02 hb]
    ring
  simp_rw [hcell, ← Finset.mul_sum]
  have hdeg_sum :
      ∑ e : BDEdge b m,
        ((if bdSrc b m e = x then (1 : ℝ) else 0) + (if bdDst b m e = x then 1 else 0)) =
      (bdDeg b m x : ℝ) := by
    rw [bdDeg_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne : bdSrc b m e ≠ bdDst b m e := bdSrc_ne_bdDst b m e
    by_cases hs : bdSrc b m e = x
    · have hd : bdDst b m e ≠ x := fun h ↦ hne (hs.trans h.symm)
      simp [hs, hd]
    · by_cases hd : bdDst b m e = x
      · simp [hs, hd]
      · simp [hs, hd]
  rw [hdeg_sum]
  ring

private theorem bdDeg_step (b ℓ : ℕ) (x : BDVertex b (ℓ + 1)) :
    bdDeg b (ℓ + 1) x =
      ∑ i : Fin (b + 2), ∑ y : BDVertex b ℓ,
        if cellMap b ℓ i y = x then bdDeg b ℓ y else 0 := by
  rw [bdDeg_def, Finset.card_filter]
  change ∑ p : Fin (b + 2) × BDEdge b ℓ,
      (if cellMap b ℓ p.1 (bdSrc b ℓ p.2) = x ∨ cellMap b ℓ p.1 (bdDst b ℓ p.2) = x
        then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : ∀ e : BDEdge b ℓ,
      (if cellMap b ℓ i (bdSrc b ℓ e) = x ∨ cellMap b ℓ i (bdDst b ℓ e) = x then 1 else 0) =
      ∑ y : BDVertex b ℓ,
        if cellMap b ℓ i y = x then
          (if bdSrc b ℓ e = y ∨ bdDst b ℓ e = y then 1 else 0)
        else 0 := by
    intro e
    by_cases hs : cellMap b ℓ i (bdSrc b ℓ e) = x
    · have hd : cellMap b ℓ i (bdDst b ℓ e) ≠ x := fun h ↦
        bdSrc_ne_bdDst b ℓ e (cellMap_injective b ℓ i (hs.trans h.symm))
      rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Or.inl hs))),
        Finset.sum_eq_single (bdSrc b ℓ e)]
      · simp [hs]
      · intro y _ hy
        have hyx : cellMap b ℓ i y ≠ x := fun h ↦ hy (cellMap_injective b ℓ i (h.trans hs.symm))
        simp [hyx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · by_cases hd : cellMap b ℓ i (bdDst b ℓ e) = x
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Or.inr hd))),
          Finset.sum_eq_single (bdDst b ℓ e)]
        · simp [hd]
        · intro y _ hy
          have hyx : cellMap b ℓ i y ≠ x := fun h ↦ hy (cellMap_injective b ℓ i (h.trans hd.symm))
          simp [hyx]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · rw [ite_eq_right_iff.mpr (fun h ↦ by rcases h with h | h <;> contradiction)]
        refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
        by_cases hyx : cellMap b ℓ i y = x
        · have hsy : bdSrc b ℓ e ≠ y := fun h ↦ hs (h ▸ hyx)
          have hdy : bdDst b ℓ e ≠ y := fun h ↦ hd (h ▸ hyx)
          simp [hyx, hsy, hdy]
        · simp [hyx]
  simp_rw [hcell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyx : cellMap b ℓ i y = x
  · simp only [hyx, ↓reduceIte, bdDeg_def, Finset.card_filter]
  · simp only [hyx, ↓reduceIte, Finset.sum_const_zero]

private theorem cellMap_eq_q1_iff {b ℓ : ℕ} (i : Fin (b + 2)) (y : BDVertex b ℓ) :
    cellMap b ℓ i y = q1Vertex b (ℓ + 1) ↔ i = ⟨b, by omega⟩ ∧ y = q1Vertex b ℓ := by
  constructor
  · intro h
    have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ) (i, y) (⟨b, by omega⟩, q1Vertex b ℓ) :=
      Quotient.exact h
    rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
    · exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact False.elim (q1Vertex_ne_q2Vertex b ℓ h2)
      · dsimp at h1; omega
    · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem cellMap_eq_q2_iff {b ℓ : ℕ} (i : Fin (b + 2)) (y : BDVertex b ℓ) :
    cellMap b ℓ i y = q2Vertex b (ℓ + 1) ↔ i = ⟨b + 1, by omega⟩ ∧ y = q2Vertex b ℓ := by
  constructor
  · intro h
    have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
        (i, y) (⟨b + 1, by omega⟩, q2Vertex b ℓ) :=
      Quotient.exact h
    rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
    · exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
    · rcases hyR with ⟨h1, _⟩ | ⟨h1, h2⟩
      · dsimp at h1; omega
      · exact False.elim (q1Vertex_ne_q2Vertex b ℓ h2.symm)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem cellMap_eq_innerLeft_iff {b ℓ : ℕ} (i : Fin (b + 2)) (y : BDVertex b ℓ) :
    cellMap b ℓ i y = innerLeftVertex b ℓ ↔
      (i = ⟨b, by omega⟩ ∧ y = q2Vertex b ℓ) ∨ (i.val < b ∧ y = q1Vertex b ℓ) := by
  constructor
  · intro h
    have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
        (i, y) (⟨b, by omega⟩, q2Vertex b ℓ) :=
      Quotient.exact h
    rcases hrel with h1 | ⟨hxL, _⟩ | ⟨_, hyR⟩
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rcases hxL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨hi, rfl⟩)
    · rfl
    · exact cellMap_middle_q1 b ℓ i hi

private theorem cellMap_eq_innerRight_iff {b ℓ : ℕ} (i : Fin (b + 2)) (y : BDVertex b ℓ) :
    cellMap b ℓ i y = innerRightVertex b ℓ ↔
      (i = ⟨b + 1, by omega⟩ ∧ y = q1Vertex b ℓ) ∨ (i.val < b ∧ y = q2Vertex b ℓ) := by
  constructor
  · intro h
    have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
        (i, y) (⟨b + 1, by omega⟩, q1Vertex b ℓ) :=
      Quotient.exact h
    rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
    · rcases hxR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hi, rfl⟩)
    · rfl
    · exact cellMap_middle_q2 b ℓ i hi

/-- Multigraph degree of $q_1 \in V_\ell$ is $1$. -/
theorem bdDeg_q1Vertex (b : ℕ) : (ℓ : ℕ) → bdDeg b ℓ (q1Vertex b ℓ) = 1
  | 0 => rfl
  | k + 1 => by
      rw [bdDeg_step]
      have hsum : (∑ i : Fin (b + 2), ∑ y : BDVertex b k,
          if cellMap b k i y = q1Vertex b (k + 1) then bdDeg b k y else 0) =
          bdDeg b k (q1Vertex b k) := by
        rw [Finset.sum_eq_single ⟨b, by omega⟩]
        · rw [Finset.sum_eq_single (q1Vertex b k)]
          · simp
          · intro y _ hy
            have hne : cellMap b k ⟨b, by omega⟩ y ≠ q1Vertex b (k + 1) := by
              rw [ne_eq, cellMap_eq_q1_iff]
              exact fun h ↦ hy h.2
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro i _ hi
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : cellMap b k i y ≠ q1Vertex b (k + 1) := by
            rw [ne_eq, cellMap_eq_q1_iff]
            exact fun h ↦ hi h.1
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum, bdDeg_q1Vertex b k]

/-- Multigraph degree of $q_2 \in V_\ell$ is $1$. -/
theorem bdDeg_q2Vertex (b : ℕ) : (ℓ : ℕ) → bdDeg b ℓ (q2Vertex b ℓ) = 1
  | 0 => rfl
  | k + 1 => by
      rw [bdDeg_step]
      have hsum : (∑ i : Fin (b + 2), ∑ y : BDVertex b k,
          if cellMap b k i y = q2Vertex b (k + 1) then bdDeg b k y else 0) =
          bdDeg b k (q2Vertex b k) := by
        rw [Finset.sum_eq_single ⟨b + 1, by omega⟩]
        · rw [Finset.sum_eq_single (q2Vertex b k)]
          · simp
          · intro y _ hy
            have hne : cellMap b k ⟨b + 1, by omega⟩ y ≠ q2Vertex b (k + 1) := by
              rw [ne_eq, cellMap_eq_q2_iff]
              exact fun h ↦ hy h.2
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro i _ hi
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : cellMap b k i y ≠ q2Vertex b (k + 1) := by
            rw [ne_eq, cellMap_eq_q2_iff]
            exact fun h ↦ hi h.1
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum, bdDeg_q2Vertex b k]

/-- Every interior vertex $x \in V_\ell \setminus V_0$ has multigraph degree $b + 1$. -/
theorem bdDeg_interior (b : ℕ) :
    (ℓ : ℕ) → (x : BDVertex b ℓ) → x ≠ q1Vertex b ℓ → x ≠ q2Vertex b ℓ →
      bdDeg b ℓ x = b + 1
  | 0, x, hx1, hx2 => by
      fin_cases x
      · exact False.elim (hx1 rfl)
      · exact False.elim (hx2 rfl)
  | k + 1, x, hx1, hx2 => by
      by_cases hL : x = innerLeftVertex b k
      · subst hL
        rw [bdDeg_step]
        have hcell : ∀ i : Fin (b + 2),
            (∑ y : BDVertex b k,
              if cellMap b k i y = innerLeftVertex b k then bdDeg b k y else 0) =
            if i.val ≤ b then 1 else 0 := by
          intro i
          by_cases hib : i.val = b
          · have hi : i = ⟨b, by omega⟩ := Fin.ext hib
            rw [hi]
            rw [Finset.sum_eq_single (q2Vertex b k)]
            · simp [bdDeg_q2Vertex]
              rfl
            · intro y _ hy
              have hne : cellMap b k ⟨b, by omega⟩ y ≠ innerLeftVertex b k := by
                rw [ne_eq, cellMap_eq_innerLeft_iff]
                rintro (⟨_, h2⟩ | ⟨hlt, _⟩)
                · exact hy h2
                · dsimp at hlt; omega
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · by_cases hlt : i.val < b
            · rw [Finset.sum_eq_single (q1Vertex b k)]
              · simp [hlt.le, bdDeg_q1Vertex, cellMap_middle_q1 b k i hlt]
              · intro y _ hy
                have hne : cellMap b k i y ≠ innerLeftVertex b k := by
                  rw [ne_eq, cellMap_eq_innerLeft_iff]
                  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                  · rw [h1] at hlt; dsimp at hlt; omega
                  · exact hy h2
                simp [hne]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            · have hi1 : i.val = b + 1 := by have := i.2; omega
              rw [ite_eq_right_iff.mpr (by omega)]
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              have hne : cellMap b k i y ≠ innerLeftVertex b k := by
                rw [ne_eq, cellMap_eq_innerLeft_iff]
                rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                · rw [h1] at hi1; dsimp at hi1; omega
                · omega
              simp [hne]
        simp_rw [hcell, ← Finset.card_filter]
        have hfilt : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val ≤ b) =
            Finset.univ.erase ⟨b + 1, by omega⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]
          have := i.2
          omega
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      · by_cases hR : x = innerRightVertex b k
        · subst hR
          rw [bdDeg_step]
          have hcell : ∀ i : Fin (b + 2),
              (∑ y : BDVertex b k,
                if cellMap b k i y = innerRightVertex b k then bdDeg b k y else 0) =
              if i.val < b ∨ i.val = b + 1 then 1 else 0 := by
            intro i
            by_cases hib1 : i.val = b + 1
            · have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
              rw [hi]
              rw [Finset.sum_eq_single (q1Vertex b k)]
              · simp [bdDeg_q1Vertex]
                rfl
              · intro y _ hy
                have hne : cellMap b k ⟨b + 1, by omega⟩ y ≠ innerRightVertex b k := by
                  rw [ne_eq, cellMap_eq_innerRight_iff]
                  rintro (⟨_, h2⟩ | ⟨hlt, _⟩)
                  · exact hy h2
                  · dsimp at hlt; omega
                simp [hne]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            · by_cases hlt : i.val < b
              · rw [Finset.sum_eq_single (q2Vertex b k)]
                · simp [hlt, bdDeg_q2Vertex, cellMap_middle_q2 b k i hlt]
                · intro y _ hy
                  have hne : cellMap b k i y ≠ innerRightVertex b k := by
                    rw [ne_eq, cellMap_eq_innerRight_iff]
                    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                    · rw [h1] at hlt; dsimp at hlt; omega
                    · exact hy h2
                  simp [hne]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
              · have hib : i.val = b := by have := i.2; omega
                rw [ite_eq_right_iff.mpr (by omega)]
                refine Finset.sum_eq_zero fun y _ ↦ ?_
                have hne : cellMap b k i y ≠ innerRightVertex b k := by
                  rw [ne_eq, cellMap_eq_innerRight_iff]
                  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                  · rw [h1] at hib; dsimp at hib; omega
                  · omega
                simp [hne]
          simp_rw [hcell, ← Finset.card_filter]
          have hfilt : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b ∨ i.val = b + 1) =
              Finset.univ.erase ⟨b, by omega⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
              ne_eq, Fin.ext_iff]
            have := i.2
            omega
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        · refine Quotient.inductionOn x (fun p hx1 hx2 hL hR ↦ ?_) hx1 hx2 hL hR
          rcases p with ⟨i₀, y₀⟩
          have hy₀1 : y₀ ≠ q1Vertex b k := by
            intro hy
            subst hy
            by_cases hib : i₀.val = b
            · have hi : i₀ = ⟨b, by omega⟩ := Fin.ext hib
              have hq : cellMap b k i₀ (q1Vertex b k) = q1Vertex b (k + 1) := by
                rw [hi]; rfl
              exact hx1 hq
            · by_cases hlt : i₀.val < b
              · exact hL (cellMap_middle_q1 b k i₀ hlt)
              · have hib1 : i₀.val = b + 1 := by have := i₀.2; omega
                have hi : i₀ = ⟨b + 1, by omega⟩ := Fin.ext hib1
                have hq : cellMap b k i₀ (q1Vertex b k) = innerRightVertex b k := by
                  rw [hi]; rfl
                exact hR hq
          have hy₀2 : y₀ ≠ q2Vertex b k := by
            intro hy
            subst hy
            by_cases hib1 : i₀.val = b + 1
            · have hi : i₀ = ⟨b + 1, by omega⟩ := Fin.ext hib1
              have hq : cellMap b k i₀ (q2Vertex b k) = q2Vertex b (k + 1) := by
                rw [hi]; rfl
              exact hx2 hq
            · by_cases hlt : i₀.val < b
              · exact hR (cellMap_middle_q2 b k i₀ hlt)
              · have hib : i₀.val = b := by have := i₀.2; omega
                have hi : i₀ = ⟨b, by omega⟩ := Fin.ext hib
                have hq : cellMap b k i₀ (q2Vertex b k) = innerLeftVertex b k := by
                  rw [hi]; rfl
                exact hL hq
          change bdDeg b (k + 1) (cellMap b k i₀ y₀) = b + 1
          rw [bdDeg_step, Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single y₀]
            · simp [bdDeg_interior b k y₀ hy₀1 hy₀2]
            · intro y _ hy
              have hne : cellMap b k i₀ y ≠ cellMap b k i₀ y₀ :=
                fun h ↦ hy (cellMap_injective b k i₀ h)
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · intro i _ hi
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : cellMap b k i y ≠ cellMap b k i₀ y₀ := by
              intro h
              have hrel : GlueRel b (q1Vertex b k) (q2Vertex b k) (i, y) (i₀, y₀) :=
                Quotient.exact h
              rcases hrel with h1 | ⟨_, hL2⟩ | ⟨_, hR2⟩
              · exact hi (congrArg Prod.fst h1)
              · rcases hL2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hy₀2 h2
                · exact hy₀1 h2
              · rcases hR2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hy₀2 h2
                · exact hy₀1 h2
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Every vertex in $V_\ell$ has strictly positive degree in $G_\ell$. -/
theorem bdDeg_pos (b ℓ : ℕ) (x : BDVertex b ℓ) : 0 < bdDeg b ℓ x := by
  by_cases hx1 : x = q1Vertex b ℓ
  · rw [hx1, bdDeg_q1Vertex]
    exact Nat.zero_lt_one
  · by_cases hx2 : x = q2Vertex b ℓ
    · rw [hx2, bdDeg_q2Vertex]
      exact Nat.zero_lt_one
    · rw [bdDeg_interior b ℓ x hx1 hx2]
      omega

/-- Total mass of an interior level-$m$ tent function $\psi_x^{(m)}$ ($x \in V_m \setminus V_0$):
$\int_{K_b} \psi_x^{(m)}\,d\mu = \frac{b + 1}{2(b + 2)^m}$. -/
theorem integral_tentFunction_interior {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m)
    (hx1 : x ≠ q1Vertex b m) (hx2 : x ≠ q2Vertex b m) :
    ∫ p, tentFunction b m x p ∂(selfSimilarMeasure b) =
      ((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m) := by
  rw [integral_tentFunction_eq_deg hb m x, bdDeg_interior b m x hx1 hx2, Nat.cast_add,
    Nat.cast_one]

private theorem energyFormLevel_add_left (b ℓ : ℕ) (f₁ f₂ g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ (f₁ + f₂) g = energyFormLevel b ℓ f₁ g + energyFormLevel b ℓ f₂ g := by
  simp only [energyFormLevel_eq_sum, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

private theorem energyFormLevel_smul_left (b ℓ : ℕ) (c : ℝ) (f g : BDVertex b ℓ → ℝ) :
    energyFormLevel b ℓ (c • f) g = c * energyFormLevel b ℓ f g := by
  simp only [energyFormLevel_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

private theorem graphEnergyLevel_add_smul (b ℓ : ℕ) (f h : BDVertex b ℓ → ℝ) (t : ℝ) :
    graphEnergyLevel b ℓ (f + t • h) =
      graphEnergyLevel b ℓ f + 2 * t * energyFormLevel b ℓ f h +
        t ^ 2 * graphEnergyLevel b ℓ h := by
  rw [← energyFormLevel_self, ← energyFormLevel_self b ℓ f, ← energyFormLevel_self b ℓ h,
    energyFormLevel_add_left,
    energyFormLevel_symm b ℓ f (f + t • h), energyFormLevel_symm b ℓ (t • h) (f + t • h),
    energyFormLevel_add_left, energyFormLevel_add_left,
    energyFormLevel_symm b ℓ f (t • h),
    energyFormLevel_smul_left, energyFormLevel_smul_left,
    energyFormLevel_symm b ℓ h (t • h), energyFormLevel_smul_left,
    energyFormLevel_symm b ℓ h f]
  ring

private theorem harmonicExtLe_add (b m : ℕ) :
    (ℓ : ℕ) → (hm : m ≤ ℓ) → (f g : BDVertex b m → ℝ) →
      harmonicExtLe b m ℓ hm (f + g) = harmonicExtLe b m ℓ hm f + harmonicExtLe b m ℓ hm g
  | 0, hm, f, g => by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simp
  | k + 1, hm, f, g => by
      by_cases hk : m ≤ k
      · ext w
        simp only [Pi.add_apply]
        rw [harmonicExtLe_succ_right b m k hk hm, harmonicExtLe_succ_right b m k hk hm,
          harmonicExtLe_succ_right b m k hk hm, harmonicExtLe_add b m k hk f g,
          ← cellHarmonicExt_add]
        rfl
      · obtain rfl : m = k + 1 := by omega
        simp

private theorem harmonicExtLe_smul (b m : ℕ) :
    (ℓ : ℕ) → (hm : m ≤ ℓ) → (c : ℝ) → (f : BDVertex b m → ℝ) →
      harmonicExtLe b m ℓ hm (c • f) = c • harmonicExtLe b m ℓ hm f
  | 0, hm, c, f => by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simp
  | k + 1, hm, c, f => by
      by_cases hk : m ≤ k
      · ext w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [harmonicExtLe_succ_right b m k hk hm, harmonicExtLe_succ_right b m k hk hm,
          harmonicExtLe_smul b m k hk c f, ← cellHarmonicExt_smul]
        rfl
      · obtain rfl : m = k + 1 := by omega
        simp

/-- Energy orthogonality of multi-step harmonic extensions against functions vanishing on $V_m$. -/
theorem energyFormLevel_harmonicExtLe_orth {b : ℕ} (hb : 1 ≤ b) (m ℓ : ℕ) (hm : m ≤ ℓ)
    (φ : BDVertex b m → ℝ) (h : BDVertex b ℓ → ℝ)
    (hh : ∀ v : BDVertex b m, h (embedLe b m ℓ hm v) = 0) :
    energyFormLevel b ℓ (harmonicExtLe b m ℓ hm φ) h = 0 := by
  let ψ := harmonicExtLe b m ℓ hm φ
  have hmin : ∀ t : ℝ, graphEnergyLevel b ℓ ψ ≤ graphEnergyLevel b ℓ (ψ + t • h) := by
    intro t
    rw [graphEnergyLevel_harmonicExtLe hb m ℓ hm φ]
    refine graphEnergyLevel_le_of_extends hb m ℓ hm φ (ψ + t • h) fun v ↦ ?_
    simp [ψ, harmonicExtLe_embedLe, hh v]
  let E := graphEnergyLevel b ℓ h
  have hE : 0 ≤ E := graphEnergyLevel_nonneg hb ℓ h
  let c := energyFormLevel b ℓ ψ h
  have hquad := hmin (-c / (E + 1))
  rw [graphEnergyLevel_add_smul] at hquad
  have hpos : 0 < E + 1 := by linarith
  have hcalc : 2 * (-c / (E + 1)) * c + (-c / (E + 1)) ^ 2 * E =
      -(c ^ 2 * (E + 2)) / (E + 1) ^ 2 := by
    field_simp [hpos.ne']
    ring
  have hle : c ^ 2 * (E + 2) ≤ 0 := by
    have h1 : 0 ≤ -(c ^ 2 * (E + 2)) / (E + 1) ^ 2 := by linarith
    have hsqpos : 0 < (E + 1) ^ 2 := sq_pos_of_pos hpos
    have h2 : 0 ≤ -(c ^ 2 * (E + 2)) :=
      (div_nonneg_iff.mp h1).resolve_right (fun hneg ↦ by linarith) |>.1
    linarith
  have hc0 : c ^ 2 = 0 := by nlinarith
  exact sq_eq_zero_iff.mp hc0

/-- Energy pairing of a harmonic extension $H_m(\varphi)$ with any $u \in \mathrm{dom}\,\mathcal{E}$
reduces to the level-$m$ form: $\mathcal{E}(H_m(\varphi), u) = \mathcal{E}_m(\varphi, u|_{V_m})$. -/
theorem energyForm_harmonicExtStar {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (φ : BDVertex b m → ℝ)
    {u : BDVertexStar b → ℝ} (hu : HasFiniteEnergy b u) :
    energyForm b (harmonicExtStar b m φ) u =
      energyFormLevel b m φ (u ∘ toVertexStar b m) := by
  let ψ := harmonicExtStar b m φ
  have hψ : HasFiniteEnergy b ψ := (graphEnergy_harmonicExtStar hb m φ).1
  have hlevel : ∀ ℓ : ℕ, m ≤ ℓ →
      energyFormLevel b ℓ (ψ ∘ toVertexStar b ℓ) (u ∘ toVertexStar b ℓ) =
        energyFormLevel b m φ (u ∘ toVertexStar b m) := by
    intro ℓ hm
    have hψℓ : ψ ∘ toVertexStar b ℓ = harmonicExtLe b m ℓ hm φ :=
      harmonicExtStar_toVertexStar_ge b m ℓ hm φ
    rw [hψℓ]
    let u₀ : BDVertex b m → ℝ := u ∘ toVertexStar b m
    let h : BDVertex b ℓ → ℝ := (u ∘ toVertexStar b ℓ) - harmonicExtLe b m ℓ hm u₀
    have hh : ∀ v : BDVertex b m, h (embedLe b m ℓ hm v) = 0 := by
      intro v
      simp [h, u₀, harmonicExtLe_embedLe, toVertexStar_embedLe]
    have hu_split : u ∘ toVertexStar b ℓ = harmonicExtLe b m ℓ hm u₀ + h := by
      ext z; simp [h]
    rw [hu_split, energyFormLevel_symm, energyFormLevel_add_left,
      energyFormLevel_symm b ℓ h _, energyFormLevel_harmonicExtLe_orth hb m ℓ hm φ h hh,
      add_zero, energyFormLevel_symm]
    rw [energyFormLevel_def, energyFormLevel_def]
    have hminus : harmonicExtLe b m ℓ hm φ - harmonicExtLe b m ℓ hm u₀ =
        harmonicExtLe b m ℓ hm (φ - u₀) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (harmonicExtLe b m ℓ hm u₀),
        ← neg_one_smul ℝ u₀, ← harmonicExtLe_smul, ← harmonicExtLe_add]
    rw [← harmonicExtLe_add, hminus, graphEnergyLevel_harmonicExtLe hb m ℓ hm,
      graphEnergyLevel_harmonicExtLe hb m ℓ hm]
  have hfin_add : HasFiniteEnergy b (ψ + u) := by
    rcases hψ with ⟨M1, hM1⟩
    rcases hu with ⟨M2, hM2⟩
    refine ⟨2 * (M1 + M2), ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    have h1 := hM1 ⟨ℓ, rfl⟩
    have h2 := hM2 ⟨ℓ, rfl⟩
    rw [energySeq_def, graphEnergyLevel_def] at h1 h2 ⊢
    dsimp only [Function.comp_apply] at h1 h2
    simp only [Function.comp_apply, Pi.add_apply]
    have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
    have hsum : ∑ e : BDEdge b ℓ,
        ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) + u (toVertexStar b ℓ (bdSrc b ℓ e))) -
          (ψ (toVertexStar b ℓ (bdDst b ℓ e)) + u (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
        2 * (∑ e : BDEdge b ℓ,
            (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
          ∑ e : BDEdge b ℓ,
            (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      nlinarith [sq_nonneg
        ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) -
          (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))))]
    calc
      (renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
          ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) + u (toVertexStar b ℓ (bdSrc b ℓ e))) -
            (ψ (toVertexStar b ℓ (bdDst b ℓ e)) + u (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
          (renormConst b) ^ (-(ℓ : ℤ)) * (2 * (∑ e : BDEdge b ℓ,
            (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
          ∑ e : BDEdge b ℓ,
            (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hr
      _ = 2 * ((renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
              (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
            (renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
              (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2) := by
        ring
      _ ≤ 2 * (M1 + M2) := by linarith
  have hfin_sub : HasFiniteEnergy b (ψ - u) := by
    rcases hψ with ⟨M1, hM1⟩
    rcases hu with ⟨M2, hM2⟩
    refine ⟨2 * (M1 + M2), ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    have h1 := hM1 ⟨ℓ, rfl⟩
    have h2 := hM2 ⟨ℓ, rfl⟩
    rw [energySeq_def, graphEnergyLevel_def] at h1 h2 ⊢
    dsimp only [Function.comp_apply] at h1 h2
    simp only [Function.comp_apply, Pi.sub_apply]
    have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
    have hsum : ∑ e : BDEdge b ℓ,
        ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdSrc b ℓ e))) -
          (ψ (toVertexStar b ℓ (bdDst b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
        2 * (∑ e : BDEdge b ℓ,
            (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
          ∑ e : BDEdge b ℓ,
            (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      nlinarith [sq_nonneg
        ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) +
          (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))))]
    calc
      (renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
          ((ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdSrc b ℓ e))) -
            (ψ (toVertexStar b ℓ (bdDst b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
          (renormConst b) ^ (-(ℓ : ℤ)) * (2 * (∑ e : BDEdge b ℓ,
            (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
          ∑ e : BDEdge b ℓ,
            (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hr
      _ = 2 * ((renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
              (ψ (toVertexStar b ℓ (bdSrc b ℓ e)) - ψ (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 +
            (renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ,
              (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2) := by
        ring
      _ ≤ 2 * (M1 + M2) := by linarith
  have ht1 : Tendsto (energySeq b (ψ + u)) atTop (𝓝 (graphEnergy b (ψ + u))) :=
    tendsto_atTop_ciSup (energySeq_monotone hb (ψ + u)) hfin_add
  have ht2 : Tendsto (energySeq b (ψ - u)) atTop (𝓝 (graphEnergy b (ψ - u))) :=
    tendsto_atTop_ciSup (energySeq_monotone hb (ψ - u)) hfin_sub
  have ht_form : Tendsto
      (fun ℓ ↦ energyFormLevel b ℓ (ψ ∘ toVertexStar b ℓ) (u ∘ toVertexStar b ℓ))
      atTop (𝓝 (energyForm b ψ u)) := by
    have hcomb := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (ht1.sub ht2)
    refine hcomb.congr fun ℓ ↦ ?_
    rw [energyFormLevel_def, energySeq_def, energySeq_def]
    rfl
  have ht_const : Tendsto
      (fun ℓ ↦ energyFormLevel b ℓ (ψ ∘ toVertexStar b ℓ) (u ∘ toVertexStar b ℓ))
      atTop (𝓝 (energyFormLevel b m φ (u ∘ toVertexStar b m))) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨m, fun ℓ hℓ ↦ (hlevel ℓ hℓ).symm⟩)
  exact tendsto_nhds_unique ht_form ht_const

/-- Energy pairing with a level-$m$ tent function $\psi_x^{(m)}$:
$\mathcal{E}(\psi_x^{(m)}, u) = -r^{-m} \deg_m(x) \Delta_m u(x)$. -/
theorem energyForm_tentFunction {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m)
    {u : BDVertexStar b → ℝ} (hu : HasFiniteEnergy b u) :
    energyForm b (harmonicExtStar b m (fun y ↦ if y = x then 1 else 0)) u =
      -((renormConst b) ^ (-(m : ℤ))) * (bdDeg b m x : ℝ) *
        graphLaplacian b m (u ∘ toVertexStar b m) x := by
  rw [energyForm_harmonicExtStar hb m _ hu, energyFormLevel_symm,
    energyFormLevel_eq_neg_sum_laplacian b m (bdDeg_pos b m)]
  rw [Finset.sum_eq_single x]
  · simp [mul_assoc]
  · intro p _ hp
    simp [hp]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end Papers.arxiv_2411_16881
