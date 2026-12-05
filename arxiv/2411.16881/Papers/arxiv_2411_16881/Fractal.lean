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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2411_16881.HarmonicExt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Bubble-Diamond Graph Limit, Resistance Metric, and Fractal Completion

Direct limit vertex set $V_* = \bigcup_{\ell \ge 0} V_\ell$, limiting graph energy
$\mathcal{E}(f)$ (`eq:graphenergy`), polarized energy inner product on
$\mathrm{dom}\,\mathcal{E} / \mathbb{R}$, resistance metric $R(p, q)$ (`eq:resistancemetric`,
Proposition 2.4), and the bubble-diamond fractal $K_b = \overline{V_*}$ (`def:bdf`) together
with its contractive cell maps $\overline{F}_i : K_b \to K_b$.

## Main declarations
- `Papers.arxiv_2411_16881.BDVertexStar`: Direct limit vertex set $V_* = \bigcup_\ell V_\ell$.
- `Papers.arxiv_2411_16881.toVertexStar`: Canonical embedding $V_\ell \hookrightarrow V_*$.
- `Papers.arxiv_2411_16881.cellMapStar`: Contractive cell map $F_i : V_* \to V_*$.
- `Papers.arxiv_2411_16881.HasFiniteEnergy`: Domain predicate $f \in \mathrm{dom}\,\mathcal{E}$.
- `Papers.arxiv_2411_16881.graphEnergy`: Graph energy $\mathcal{E}(f)$ on $V_*$.
- `Papers.arxiv_2411_16881.energyForm`: Polarized bilinear energy form $\mathcal{E}(f, g)$.
- `Papers.arxiv_2411_16881.resistanceDist`: Resistance metric $R(p, q)$ on $V_*$.
- `Papers.arxiv_2411_16881.BubbleDiamondFractal`: Bubble-diamond fractal $K_b$ as the
  resistance-metric completion of $V_*$ (`def:bdf`).
- `Papers.arxiv_2411_16881.fractalCellMap`: Continuous contractive cell map
  $\overline{F}_i : K_b \to K_b$.

## Source correspondence
- `eq:graphenergy` (Section 2.2): `HasFiniteEnergy`, `graphEnergy`.
- `eq:resistancemetric` (Section 2.2): `resistanceDist`, `resistanceDist_spec`.
- Proposition 2.4 (Section 2.2): `graphEnergy_eq_zero_iff_const`, `instMetricSpaceBDVertexStar`.
- `def:bdf` (Section 2.2): `BubbleDiamondFractal`, `fractalCellMap`.

## Formalization Notes
- None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_16881

theorem harmonicExtLe_trans (b ℓ₁ ℓ₂ ℓ₃ : ℕ) (h₁ : ℓ₁ ≤ ℓ₂) (h₂ : ℓ₂ ≤ ℓ₃)
    (h₃ : ℓ₁ ≤ ℓ₃) (g : BDVertex b ℓ₁ → ℝ) :
    harmonicExtLe b ℓ₁ ℓ₃ h₃ g = harmonicExtLe b ℓ₂ ℓ₃ h₂ (harmonicExtLe b ℓ₁ ℓ₂ h₁ g) := by
  induction ℓ₃ with
  | zero =>
      obtain rfl : ℓ₂ = 0 := Nat.le_zero.mp h₂
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h₁
      simp
  | succ k ih =>
      by_cases hk2 : ℓ₂ ≤ k
      · have hk1 : ℓ₁ ≤ k := h₁.trans hk2
        rw [harmonicExtLe_succ_right b ℓ₁ k hk1 h₃,
          harmonicExtLe_succ_right b ℓ₂ k hk2 h₂, ih hk2 hk1]
      · obtain rfl : ℓ₂ = k + 1 := by omega
        simp

/-- Equivalence relation identifying vertices across levels $V_\ell \hookrightarrow V_{\ell+1}$
in the direct limit $V_* = \bigcup_{\ell \ge 0} V_\ell$. -/
def StarRel (b : ℕ) (x y : Σ ℓ : ℕ, BDVertex b ℓ) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
    embedLe b x.1 k hx x.2 = embedLe b y.1 k hy y.2

/-- `StarRel b` is an equivalence relation on graded vertices `Σ ℓ, BDVertex b ℓ`. -/
theorem starRel_equivalence (b : ℕ) : Equivalence (StarRel b) where
  refl x := ⟨x.1, le_refl _, le_refl _, rfl⟩
  symm h := by
    rcases h with ⟨k, hx, hy, heq⟩
    exact ⟨k, hy, hx, heq.symm⟩
  trans {x y z} hxy hyz := by
    rcases hxy with ⟨k₁, hx₁, hy₁, hxy⟩
    rcases hyz with ⟨k₂, hy₂, hz₂, hyz⟩
    refine ⟨max k₁ k₂, hx₁.trans (le_max_left k₁ k₂), hz₂.trans (le_max_right k₁ k₂), ?_⟩
    have h1 := congrArg (embedLe b k₁ (max k₁ k₂) (le_max_left k₁ k₂)) hxy
    have h2 := congrArg (embedLe b k₂ (max k₁ k₂) (le_max_right k₁ k₂)) hyz
    have hx' := embedLe_trans b x.1 k₁ (max k₁ k₂) hx₁ (le_max_left k₁ k₂)
      (hx₁.trans (le_max_left k₁ k₂)) x.2
    have hy' := embedLe_trans b y.1 k₁ (max k₁ k₂) hy₁ (le_max_left k₁ k₂)
      (hy₁.trans (le_max_left k₁ k₂)) y.2
    have hy'' := embedLe_trans b y.1 k₂ (max k₁ k₂) hy₂ (le_max_right k₁ k₂)
      (hy₂.trans (le_max_right k₁ k₂)) y.2
    have hz' := embedLe_trans b z.1 k₂ (max k₁ k₂) hz₂ (le_max_right k₁ k₂)
      (hz₂.trans (le_max_right k₁ k₂)) z.2
    rw [← hx', ← hy'] at h1
    rw [← hy'', ← hz'] at h2
    exact h1.trans h2

/-- Setoid defining the direct limit vertex set $V_* = \bigcup_{\ell \ge 0} V_\ell$. -/
def bdVertexStarSetoid (b : ℕ) : Setoid (Σ ℓ : ℕ, BDVertex b ℓ) where
  r := StarRel b
  iseqv := starRel_equivalence b

/-- Direct limit vertex set $V_* = \bigcup_{\ell \ge 0} V_\ell$ of the bubble-diamond graph
approximations. -/
abbrev BDVertexStar (b : ℕ) : Type :=
  Quotient (bdVertexStarSetoid b)

/-- Canonical embedding $V_\ell \hookrightarrow V_*$. -/
def toVertexStar (b ℓ : ℕ) (v : BDVertex b ℓ) : BDVertexStar b :=
  Quotient.mk (bdVertexStarSetoid b) ⟨ℓ, v⟩

theorem toVertexStar_embedStep (b ℓ : ℕ) (v : BDVertex b ℓ) :
    toVertexStar b (ℓ + 1) (embedStep b ℓ v) = toVertexStar b ℓ v := by
  apply Quotient.sound
  refine ⟨ℓ + 1, le_refl _, Nat.le_succ ℓ, ?_⟩
  rw [embedLe_refl, embedLe_succ_right b ℓ ℓ (le_refl ℓ), embedLe_refl]

theorem toVertexStar_embedLe (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (v : BDVertex b ℓ₁) :
    toVertexStar b ℓ₂ (embedLe b ℓ₁ ℓ₂ h v) = toVertexStar b ℓ₁ v := by
  apply Quotient.sound
  refine ⟨ℓ₂, le_refl _, h, ?_⟩
  rw [embedLe_refl]

theorem toVertexStar_injective (b ℓ : ℕ) : Function.Injective (toVertexStar b ℓ) := by
  intro u v h
  rcases Quotient.exact h with ⟨k, hu, hv, heq⟩
  exact embedLe_injective b ℓ k hu heq

/-- Left boundary vertex $q_1 \in V_*$. -/
def q1Star (b : ℕ) : BDVertexStar b :=
  toVertexStar b 0 (q1Vertex b 0)

/-- Right boundary vertex $q_2 \in V_*$. -/
def q2Star (b : ℕ) : BDVertexStar b :=
  toVertexStar b 0 (q2Vertex b 0)

@[simp]
theorem toVertexStar_q1Vertex (b ℓ : ℕ) :
    toVertexStar b ℓ (q1Vertex b ℓ) = q1Star b := by
  rw [← embedLe_q1Vertex b 0 ℓ (Nat.zero_le ℓ), toVertexStar_embedLe]
  rfl

@[simp]
theorem toVertexStar_q2Vertex (b ℓ : ℕ) :
    toVertexStar b ℓ (q2Vertex b ℓ) = q2Star b := by
  rw [← embedLe_q2Vertex b 0 ℓ (Nat.zero_le ℓ), toVertexStar_embedLe]
  rfl

theorem q1Star_ne_q2Star (b : ℕ) : q1Star b ≠ q2Star b := by
  intro h
  exact q1Vertex_ne_q2Vertex b 0 (toVertexStar_injective b 0 h)

theorem embedLe_cellMap (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (h' : ℓ₁ + 1 ≤ ℓ₂ + 1)
    (i : Fin (b + 2)) (v : BDVertex b ℓ₁) :
    embedLe b (ℓ₁ + 1) (ℓ₂ + 1) h' (cellMap b ℓ₁ i v) =
      cellMap b ℓ₂ i (embedLe b ℓ₁ ℓ₂ h v) := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [embedLe_succ_right b (ℓ₁ + 1) (k + 1) (Nat.add_le_add_right hk 1) h',
          embedLe_succ_right b ℓ₁ k hk h, ih hk (Nat.add_le_add_right hk 1), embedStep_cellMap]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

/-- Gluing cell map $F_i : V_* \to V_*$ extending $F_i^\ell : V_\ell \to V_{\ell+1}$. -/
def cellMapStar (b : ℕ) (i : Fin (b + 2)) : BDVertexStar b → BDVertexStar b :=
  Quotient.lift
    (fun x : Σ ℓ : ℕ, BDVertex b ℓ ↦ toVertexStar b (x.1 + 1) (cellMap b x.1 i x.2))
    (by
      intro x y ⟨k, hx, hy, heq⟩
      apply Quotient.sound
      refine ⟨k + 1, Nat.add_le_add_right hx 1, Nat.add_le_add_right hy 1, ?_⟩
      rw [embedLe_cellMap b x.1 k hx (Nat.add_le_add_right hx 1),
        embedLe_cellMap b y.1 k hy (Nat.add_le_add_right hy 1), heq])

@[simp]
theorem cellMapStar_toVertexStar (b ℓ : ℕ) (i : Fin (b + 2)) (v : BDVertex b ℓ) :
    cellMapStar b i (toVertexStar b ℓ v) = toVertexStar b (ℓ + 1) (cellMap b ℓ i v) :=
  rfl

/-- Sequence of level-$\ell$ graph energies $\ell \mapsto \mathcal{E}_\ell(f|_{V_\ell})$. -/
def energySeq (b : ℕ) (f : BDVertexStar b → ℝ) (ℓ : ℕ) : ℝ :=
  graphEnergyLevel b ℓ (f ∘ toVertexStar b ℓ)

theorem energySeq_def (b : ℕ) (f : BDVertexStar b → ℝ) (ℓ : ℕ) :
    energySeq b f ℓ = graphEnergyLevel b ℓ (f ∘ toVertexStar b ℓ) :=
  rfl

theorem energySeq_monotone {b : ℕ} (hb : 1 ≤ b) (f : BDVertexStar b → ℝ) :
    Monotone (energySeq b f) := by
  refine monotone_nat_of_le_succ fun ℓ ↦ ?_
  refine graphEnergyLevel_le_succ hb ℓ _ _ fun v ↦ ?_
  simp only [Function.comp_apply, toVertexStar_embedStep]

/-- Domain predicate $\mathrm{dom}\,\mathcal{E}$: functions on $V_*$ with uniformly bounded
level energies. -/
def HasFiniteEnergy (b : ℕ) (f : BDVertexStar b → ℝ) : Prop :=
  BddAbove (Set.range (energySeq b f))

/-- Limiting graph energy $\mathcal{E}(f) = \sup_\ell \mathcal{E}_\ell(f|_{V_\ell})$ on $V_*$
(`eq:graphenergy`). -/
def graphEnergy (b : ℕ) (f : BDVertexStar b → ℝ) : ℝ :=
  ⨆ ℓ, energySeq b f ℓ

theorem graphEnergy_def (b : ℕ) (f : BDVertexStar b → ℝ) :
    graphEnergy b f = ⨆ ℓ, energySeq b f ℓ :=
  rfl

/-- Polarized bilinear energy form $\mathcal{E}(f, g)$ on $V_*$ (`eq:polarizationidentity`). -/
def energyForm (b : ℕ) (f g : BDVertexStar b → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (graphEnergy b (f + g) - graphEnergy b (f - g))

theorem energyForm_def (b : ℕ) (f g : BDVertexStar b → ℝ) :
    energyForm b f g = (1 / 4 : ℝ) * (graphEnergy b (f + g) - graphEnergy b (f - g)) :=
  rfl

theorem graphEnergy_nonneg {b : ℕ} (hb : 1 ≤ b) (f : BDVertexStar b → ℝ) :
    0 ≤ graphEnergy b f := by
  by_cases hf : HasFiniteEnergy b f
  · exact le_ciSup_of_le hf 0 (graphEnergyLevel_nonneg hb 0 _)
  · rw [graphEnergy, Real.iSup_of_not_bddAbove hf]

theorem energySeq_le_graphEnergy {b : ℕ} {f : BDVertexStar b → ℝ}
    (hf : HasFiniteEnergy b f) (ℓ : ℕ) :
    energySeq b f ℓ ≤ graphEnergy b f :=
  le_ciSup hf ℓ

theorem graphEnergy_const (b : ℕ) (c : ℝ) :
    graphEnergy b (Function.const (BDVertexStar b) c) = 0 := by
  have h0 : ∀ ℓ : ℕ, energySeq b (Function.const (BDVertexStar b) c) ℓ = 0 := by
    intro ℓ
    unfold energySeq
    rw [graphEnergyLevel_def]
    simp
  unfold graphEnergy
  simp [h0]

theorem hasFiniteEnergy_const (b : ℕ) (c : ℝ) :
    HasFiniteEnergy b (Function.const (BDVertexStar b) c) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  unfold energySeq
  rw [graphEnergyLevel_def]
  simp

theorem graphEnergy_cellMapStar_le {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    {f : BDVertexStar b → ℝ} (hf : HasFiniteEnergy b f) :
    HasFiniteEnergy b (f ∘ cellMapStar b i) ∧
      graphEnergy b (f ∘ cellMapStar b i) ≤ renormConst b * graphEnergy b f := by
  have hstep : ∀ ℓ : ℕ,
      energySeq b (f ∘ cellMapStar b i) ℓ ≤ renormConst b * energySeq b f (ℓ + 1) := by
    intro ℓ
    unfold energySeq
    rw [graphEnergyLevel_succ hb ℓ (f ∘ toVertexStar b (ℓ + 1))]
    have hr : 0 < renormConst b := renormConst_pos hb
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hcomp :
        ((f ∘ cellMapStar b i) ∘ toVertexStar b ℓ) =
          (f ∘ toVertexStar b (ℓ + 1)) ∘ cellMap b ℓ i := by
      ext v
      rfl
    rw [hcomp]
    exact Finset.single_le_sum
      (f := fun j : Fin (b + 2) ↦
        graphEnergyLevel b ℓ ((f ∘ toVertexStar b (ℓ + 1)) ∘ cellMap b ℓ j))
      (fun j _ ↦ graphEnergyLevel_nonneg hb ℓ _) (Finset.mem_univ i)
  have hbdd : HasFiniteEnergy b (f ∘ cellMapStar b i) := by
    rcases hf with ⟨M, hM⟩
    refine ⟨renormConst b * M, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    exact (hstep ℓ).trans
      (mul_le_mul_of_nonneg_left (hM ⟨ℓ + 1, rfl⟩) (renormConst_pos hb).le)
  refine ⟨hbdd, ?_⟩
  refine ciSup_le fun ℓ ↦ ?_
  exact (hstep ℓ).trans
    (mul_le_mul_of_nonneg_left (energySeq_le_graphEnergy hf (ℓ + 1)) (renormConst_pos hb).le)

/-- Harmonic extension of a level-$\ell$ function $g : V_\ell \to \mathbb{R}$ to all of $V_*$. -/
def harmonicExtStar (b ℓ : ℕ) (g : BDVertex b ℓ → ℝ) : BDVertexStar b → ℝ :=
  Quotient.lift
    (fun x : Σ m : ℕ, BDVertex b m ↦
      harmonicExtLe b ℓ (max ℓ x.1) (le_max_left ℓ x.1) g
        (embedLe b x.1 (max ℓ x.1) (le_max_right ℓ x.1) x.2))
    (by
      intro x y ⟨k, hx, hy, heq⟩
      let M := max (max ℓ x.1) (max (max ℓ y.1) k)
      have hMx : max ℓ x.1 ≤ M := le_max_left _ _
      have hMy : max ℓ y.1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hMk : k ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have h1 :
          harmonicExtLe b ℓ M ((le_max_left ℓ x.1).trans hMx) g
            (embedLe b (max ℓ x.1) M hMx
              (embedLe b x.1 (max ℓ x.1) (le_max_right ℓ x.1) x.2)) =
          harmonicExtLe b ℓ (max ℓ x.1) (le_max_left ℓ x.1) g
            (embedLe b x.1 (max ℓ x.1) (le_max_right ℓ x.1) x.2) := by
        rw [harmonicExtLe_trans b ℓ (max ℓ x.1) M (le_max_left ℓ x.1) hMx,
          harmonicExtLe_embedLe]
      have h2 :
          harmonicExtLe b ℓ M ((le_max_left ℓ y.1).trans hMy) g
            (embedLe b (max ℓ y.1) M hMy
              (embedLe b y.1 (max ℓ y.1) (le_max_right ℓ y.1) y.2)) =
          harmonicExtLe b ℓ (max ℓ y.1) (le_max_left ℓ y.1) g
            (embedLe b y.1 (max ℓ y.1) (le_max_right ℓ y.1) y.2) := by
        rw [harmonicExtLe_trans b ℓ (max ℓ y.1) M (le_max_left ℓ y.1) hMy,
          harmonicExtLe_embedLe]
      have hv :
          embedLe b (max ℓ x.1) M hMx (embedLe b x.1 (max ℓ x.1) (le_max_right ℓ x.1) x.2) =
          embedLe b (max ℓ y.1) M hMy (embedLe b y.1 (max ℓ y.1) (le_max_right ℓ y.1) y.2) := by
        rw [← embedLe_trans b x.1 (max ℓ x.1) M (le_max_right ℓ x.1) hMx (hx.trans hMk),
          ← embedLe_trans b y.1 (max ℓ y.1) M (le_max_right ℓ y.1) hMy (hy.trans hMk),
          embedLe_trans b x.1 k M hx hMk (hx.trans hMk),
          embedLe_trans b y.1 k M hy hMk (hy.trans hMk), heq]
      rw [← h1, ← h2, hv])

theorem harmonicExtStar_toVertexStar (b ℓ : ℕ) (g : BDVertex b ℓ → ℝ) (v : BDVertex b ℓ) :
    harmonicExtStar b ℓ g (toVertexStar b ℓ v) = g v := by
  change harmonicExtLe b ℓ (max ℓ ℓ) (le_max_left ℓ ℓ) g
    (embedLe b ℓ (max ℓ ℓ) (le_max_right ℓ ℓ) v) = g v
  exact harmonicExtLe_embedLe b ℓ (max ℓ ℓ) (le_max_left ℓ ℓ) g v

theorem harmonicExtStar_toVertexStar_ge (b ℓ m : ℕ) (hm : ℓ ≤ m) (g : BDVertex b ℓ → ℝ) :
    (harmonicExtStar b ℓ g) ∘ toVertexStar b m = harmonicExtLe b ℓ m hm g := by
  ext v
  change harmonicExtLe b ℓ (max ℓ m) (le_max_left ℓ m) g
    (embedLe b m (max ℓ m) (le_max_right ℓ m) v) = harmonicExtLe b ℓ m hm g v
  rw [harmonicExtLe_trans b ℓ m (max ℓ m) hm (le_max_right ℓ m) (le_max_left ℓ m),
    harmonicExtLe_embedLe]

theorem graphEnergy_harmonicExtStar {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) (g : BDVertex b ℓ → ℝ) :
    HasFiniteEnergy b (harmonicExtStar b ℓ g) ∧
      graphEnergy b (harmonicExtStar b ℓ g) = graphEnergyLevel b ℓ g := by
  have hat : energySeq b (harmonicExtStar b ℓ g) ℓ = graphEnergyLevel b ℓ g := by
    unfold energySeq
    have heq : (harmonicExtStar b ℓ g) ∘ toVertexStar b ℓ = g :=
      funext (harmonicExtStar_toVertexStar b ℓ g)
    rw [heq]
  have hbound : ∀ m : ℕ, energySeq b (harmonicExtStar b ℓ g) m ≤ graphEnergyLevel b ℓ g := by
    intro m
    by_cases hm : ℓ ≤ m
    · unfold energySeq
      rw [harmonicExtStar_toVertexStar_ge b ℓ m hm g, graphEnergyLevel_harmonicExtLe hb ℓ m hm]
    · exact (energySeq_monotone hb (harmonicExtStar b ℓ g) (by omega)).trans_eq hat
  have hfin : HasFiniteEnergy b (harmonicExtStar b ℓ g) := by
    refine ⟨graphEnergyLevel b ℓ g, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hbound m
  refine ⟨hfin, le_antisymm (ciSup_le hbound) ?_⟩
  exact hat ▸ energySeq_le_graphEnergy hfin ℓ

/-- Six-cell diameter bound on level $\ell$: for all $u, v \in V_\ell$ and
$f : V_\ell \to \mathbb{R}$, $|f(u) - f(v)| \le 2 \cdot 6^\ell \sqrt{\mathcal{E}_\ell(f)}$. -/
theorem vertex_abs_sub_le_energy {b : ℕ} (hb : 1 ≤ b) :
    (ℓ : ℕ) → ∀ (f : BDVertex b ℓ → ℝ) (u v : BDVertex b ℓ),
      |f u - f v| ≤ 2 * (6 : ℝ) ^ ℓ * Real.sqrt (graphEnergyLevel b ℓ f)
  | 0, f, u, v => by
      rw [pow_zero, mul_one, graphEnergyLevel_zero, Real.sqrt_sq_eq_abs]
      have hu : u = q1Vertex b 0 ∨ u = q2Vertex b 0 := by
        change Fin 2 at u
        fin_cases u <;> [left; right] <;> rfl
      have hv : v = q1Vertex b 0 ∨ v = q2Vertex b 0 := by
        change Fin 2 at v
        fin_cases v <;> [left; right] <;> rfl
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp
      · linarith [abs_nonneg (f (q1Vertex b 0) - f (q2Vertex b 0))]
      · rw [abs_sub_comm]
        linarith [abs_nonneg (f (q1Vertex b 0) - f (q2Vertex b 0))]
      · simp
  | k + 1, f, u, v => by
      have hend : ∀ (i : Fin (b + 2)) (w : BDVertex b k),
          |f (cellMap b k i w) - f (cellMap b k i (q1Vertex b k))| ≤
            2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
        intro i w
        have hcell : graphEnergyLevel b k (f ∘ cellMap b k i) ≤
            graphEnergyLevel b (k + 1) f := by
          rw [graphEnergyLevel_succ hb k f]
          have hr : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
          have hrpos : 0 < renormConst b := renormConst_pos hb
          have h1 : graphEnergyLevel b k (f ∘ cellMap b k i) ≤
              ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) :=
            Finset.single_le_sum
              (f := fun j : Fin (b + 2) ↦ graphEnergyLevel b k (f ∘ cellMap b k j))
              (fun j _ ↦ graphEnergyLevel_nonneg hb k _) (Finset.mem_univ i)
          have h2 : 1 ≤ (renormConst b)⁻¹ := (one_le_inv₀ hrpos).mpr hr.le
          calc
            graphEnergyLevel b k (f ∘ cellMap b k i) =
                1 * graphEnergyLevel b k (f ∘ cellMap b k i) := (one_mul _).symm
            _ ≤ (renormConst b)⁻¹ *
                  ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) :=
                mul_le_mul h2 h1 (graphEnergyLevel_nonneg hb k _) (inv_nonneg.mpr hrpos.le)
        calc
          |f (cellMap b k i w) - f (cellMap b k i (q1Vertex b k))| ≤
              2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b k (f ∘ cellMap b k i)) :=
            vertex_abs_sub_le_energy hb k (f ∘ cellMap b k i) w (q1Vertex b k)
          _ ≤ 2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcell) (by positivity)
      have hdist_q1 : ∀ z : BDVertex b (k + 1),
          |f z - f (q1Vertex b (k + 1))| ≤
            3 * (2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f)) := by
        intro z
        refine Quotient.inductionOn z fun p ↦ ?_
        rcases p with ⟨i, w⟩
        have hstep1 := hend i w
        have hq1_eq : cellMap b k ⟨b, by omega⟩ (q1Vertex b k) = q1Vertex b (k + 1) :=
          cellMap_left_q1 b k
        have hp1_eq : cellMap b k ⟨b, by omega⟩ (q2Vertex b k) = innerLeftVertex b k := rfl
        have hp2_eq : cellMap b k ⟨b + 1, by omega⟩ (q1Vertex b k) = innerRightVertex b k := rfl
        have h_p1_q1 : |f (innerLeftVertex b k) - f (q1Vertex b (k + 1))| ≤
            2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
          rw [← hp1_eq, ← hq1_eq]
          exact hend ⟨b, by omega⟩ (q2Vertex b k)
        have h_p2_p1 : |f (innerRightVertex b k) - f (innerLeftVertex b k)| ≤
            2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
          have h0lt : (0 : Fin (b + 2)).val < b := by dsimp; omega
          rw [← cellMap_middle_q2 b k 0 h0lt, ← cellMap_middle_q1 b k 0 h0lt]
          exact hend 0 (q2Vertex b k)
        by_cases hlt : i.val < b
        · have hiq1 : cellMap b k i (q1Vertex b k) = innerLeftVertex b k :=
            cellMap_middle_q1 b k i hlt
          rw [hiq1] at hstep1
          calc
            |f (cellMap b k i w) - f (q1Vertex b (k + 1))| ≤
                |f (cellMap b k i w) - f (innerLeftVertex b k)| +
                  |f (innerLeftVertex b k) - f (q1Vertex b (k + 1))| := abs_sub_le _ _ _
            _ ≤ 2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) +
                  2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) :=
                add_le_add hstep1 h_p1_q1
            _ ≤ 3 * (2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f)) := by
                have : 0 ≤ 2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
                  positivity
                linarith
        · have hcases : i.val = b ∨ i.val = b + 1 := by
            have := i.2
            omega
          rcases hcases with hib | hib1
          · have hi : i = ⟨b, by omega⟩ := Fin.ext hib
            rw [hi] at hstep1 ⊢
            rw [hq1_eq] at hstep1
            change |f (cellMap b k ⟨b, by omega⟩ w) - f (q1Vertex b (k + 1))| ≤ _
            have : 0 ≤ 2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
              positivity
            linarith
          · have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
            rw [hi] at hstep1 ⊢
            rw [hp2_eq] at hstep1
            change |f (cellMap b k ⟨b + 1, by omega⟩ w) - f (q1Vertex b (k + 1))| ≤ _
            have htri1 := abs_sub_le (f (cellMap b k ⟨b + 1, by omega⟩ w))
              (f (innerRightVertex b k)) (f (q1Vertex b (k + 1)))
            have htri2 := abs_sub_le (f (innerRightVertex b k))
              (f (innerLeftVertex b k)) (f (q1Vertex b (k + 1)))
            linarith
      calc
        |f u - f v| ≤ |f u - f (q1Vertex b (k + 1))| + |f v - f (q1Vertex b (k + 1))| := by
          rw [abs_sub_comm (f v)]
          exact abs_sub_le _ _ _
        _ ≤ 3 * (2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f)) +
              3 * (2 * (6 : ℝ) ^ k * Real.sqrt (graphEnergyLevel b (k + 1) f)) :=
            add_le_add (hdist_q1 u) (hdist_q1 v)
        _ = 2 * (6 : ℝ) ^ (k + 1) * Real.sqrt (graphEnergyLevel b (k + 1) f) := by
            rw [pow_succ]
            ring

theorem graphEnergyLevel_eq_zero_iff_const {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ)
    (f : BDVertex b ℓ → ℝ) :
    graphEnergyLevel b ℓ f = 0 ↔ ∃ c : ℝ, f = Function.const (BDVertex b ℓ) c := by
  constructor
  · intro h0
    refine ⟨f (q1Vertex b ℓ), funext fun u ↦ ?_⟩
    have habs := vertex_abs_sub_le_energy hb ℓ f u (q1Vertex b ℓ)
    rw [h0, Real.sqrt_zero, mul_zero] at habs
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  · rintro ⟨c, rfl⟩
    rw [graphEnergyLevel_def]
    simp

/-- A function with finite energy has zero graph energy if and only if it is constant
(Proposition 2.4). -/
theorem graphEnergy_eq_zero_iff_const {b : ℕ} (hb : 1 ≤ b) {f : BDVertexStar b → ℝ}
    (hf : HasFiniteEnergy b f) :
    graphEnergy b f = 0 ↔ ∃ c : ℝ, f = Function.const (BDVertexStar b) c := by
  constructor
  · intro h0
    refine ⟨f (q1Star b), funext fun p ↦ ?_⟩
    refine Quotient.inductionOn p fun ⟨ℓ, u⟩ ↦ ?_
    have hle : energySeq b f ℓ ≤ 0 := h0 ▸ energySeq_le_graphEnergy hf ℓ
    have heq0 : energySeq b f ℓ = 0 := le_antisymm hle (graphEnergyLevel_nonneg hb ℓ _)
    rcases (graphEnergyLevel_eq_zero_iff_const hb ℓ (f ∘ toVertexStar b ℓ)).mp heq0 with ⟨c, hc⟩
    have hu : f (toVertexStar b ℓ u) = c := congrFun hc u
    have hq1 : f (q1Star b) = c := by
      rw [← toVertexStar_q1Vertex b ℓ]
      exact congrFun hc (q1Vertex b ℓ)
    exact hu.trans hq1.symm
  · rintro ⟨c, rfl⟩
    exact graphEnergy_const b c

/-- Resistance quotient set `{ (f(p) - f(q))^2 / ℰ(f) | f ∈ dom ℰ, ℰ(f) > 0 }`. -/
def resistanceSet (b : ℕ) (p q : BDVertexStar b) : Set ℝ :=
  { r : ℝ | ∃ f : BDVertexStar b → ℝ,
      HasFiniteEnergy b f ∧ 0 < graphEnergy b f ∧ r = (f p - f q) ^ 2 / graphEnergy b f }

theorem resistanceSet_def (b : ℕ) (p q : BDVertexStar b) :
    resistanceSet b p q =
      { r : ℝ | ∃ f : BDVertexStar b → ℝ,
          HasFiniteEnergy b f ∧ 0 < graphEnergy b f ∧ r = (f p - f q) ^ 2 / graphEnergy b f } :=
  rfl

/-- Resistance metric $R(p, q)$ on $V_*$ (`eq:resistancemetric`, extended by the discrete metric
when $b = 0$). -/
def resistanceDist (b : ℕ) (p q : BDVertexStar b) : ℝ := by
  classical
  exact if p = q then 0 else if 1 ≤ b then sSup (resistanceSet b p q) else 1

theorem resistanceDist_def (b : ℕ) (p q : BDVertexStar b) :
    resistanceDist b p q =
      @ite _ (p = q) (Classical.propDecidable _) 0
        (if 1 ≤ b then sSup (resistanceSet b p q) else 1) := by
  unfold resistanceDist
  classical
  split_ifs <;> rfl

theorem resistanceDist_self (b : ℕ) (p : BDVertexStar b) : resistanceDist b p p = 0 := by
  unfold resistanceDist
  classical
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

theorem resistanceDist_comm (b : ℕ) (p q : BDVertexStar b) :
    resistanceDist b p q = resistanceDist b q p := by
  unfold resistanceDist
  classical
  by_cases h : p = q
  · subst h; simp
  · have h' : q ≠ p := Ne.symm h
    rw [ite_eq_right_iff.mpr (fun hpq ↦ False.elim (h hpq)),
      ite_eq_right_iff.mpr (fun hqp ↦ False.elim (h' hqp))]
    by_cases hb : 1 ≤ b
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb)),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
      congr 1
      ext r
      simp only [resistanceSet, Set.mem_ofPred_eq]
      constructor <;>
        (rintro ⟨f, hf, hpos, rfl⟩; refine ⟨f, hf, hpos, ?_⟩; ring)
    · rw [ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hb h1)),
        ite_eq_right_iff.mpr (fun h1 ↦ False.elim (hb h1))]

theorem resistanceSet_exists_pos {b : ℕ} (hb : 1 ≤ b) {p q : BDVertexStar b} (hpq : p ≠ q) :
    ∃ r ∈ resistanceSet b p q, 0 < r := by
  refine Quotient.inductionOn₂ p q (fun ⟨ℓ₁, u₁⟩ ⟨ℓ₂, u₂⟩ hpq ↦ ?_) hpq
  let ℓ := max ℓ₁ ℓ₂
  let u := embedLe b ℓ₁ ℓ (le_max_left ℓ₁ ℓ₂) u₁
  let v := embedLe b ℓ₂ ℓ (le_max_right ℓ₁ ℓ₂) u₂
  have hp : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₁, u₁⟩ = toVertexStar b ℓ u :=
    (toVertexStar_embedLe b ℓ₁ ℓ (le_max_left ℓ₁ ℓ₂) u₁).symm
  have hq : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₂, u₂⟩ = toVertexStar b ℓ v :=
    (toVertexStar_embedLe b ℓ₂ ℓ (le_max_right ℓ₁ ℓ₂) u₂).symm
  have huv : u ≠ v := fun h ↦ hpq (hp.trans ((congrArg (toVertexStar b ℓ) h).trans hq.symm))
  let g : BDVertex b ℓ → ℝ := fun x ↦ if x = u then 1 else 0
  let f := harmonicExtStar b ℓ g
  have hfp : f (toVertexStar b ℓ u) = 1 := by
    dsimp only [f]
    rw [harmonicExtStar_toVertexStar]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  have hfq : f (toVertexStar b ℓ v) = 0 := by
    dsimp only [f]
    rw [harmonicExtStar_toVertexStar]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (huv h.symm)
  obtain ⟨hfin, _⟩ := graphEnergy_harmonicExtStar hb ℓ g
  have hpos : 0 < graphEnergy b f := by
    refine lt_of_le_of_ne (graphEnergy_nonneg hb f) fun h0 ↦ ?_
    rcases (graphEnergy_eq_zero_iff_const hb hfin).mp h0.symm with ⟨c, hc⟩
    have h1 : f (toVertexStar b ℓ u) = c := congrFun hc _
    have h2 : f (toVertexStar b ℓ v) = c := congrFun hc _
    linarith
  refine ⟨(f (toVertexStar b ℓ u) - f (toVertexStar b ℓ v)) ^ 2 / graphEnergy b f, ?_, ?_⟩
  · rw [hp, hq]
    exact ⟨f, hfin, hpos, rfl⟩
  · rw [hfp, hfq]
    positivity

theorem resistanceSet_nonempty {b : ℕ} (hb : 1 ≤ b) {p q : BDVertexStar b} (hpq : p ≠ q) :
    (resistanceSet b p q).Nonempty := by
  obtain ⟨r, hr, _⟩ := resistanceSet_exists_pos hb hpq
  exact ⟨r, hr⟩

theorem resistanceSet_bddAbove {b : ℕ} (hb : 1 ≤ b) (p q : BDVertexStar b) :
    BddAbove (resistanceSet b p q) := by
  refine Quotient.inductionOn₂ p q fun ⟨ℓ₁, u₁⟩ ⟨ℓ₂, u₂⟩ ↦ ?_
  let ℓ := max ℓ₁ ℓ₂
  let u := embedLe b ℓ₁ ℓ (le_max_left ℓ₁ ℓ₂) u₁
  let v := embedLe b ℓ₂ ℓ (le_max_right ℓ₁ ℓ₂) u₂
  have hp : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₁, u₁⟩ = toVertexStar b ℓ u :=
    (toVertexStar_embedLe b ℓ₁ ℓ (le_max_left ℓ₁ ℓ₂) u₁).symm
  have hq : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₂, u₂⟩ = toVertexStar b ℓ v :=
    (toVertexStar_embedLe b ℓ₂ ℓ (le_max_right ℓ₁ ℓ₂) u₂).symm
  rw [hp, hq]
  refine ⟨(2 * (6 : ℝ) ^ ℓ) ^ 2, ?_⟩
  rintro _ ⟨f, hf, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  have habs := vertex_abs_sub_le_energy hb ℓ (f ∘ toVertexStar b ℓ) u v
  have hsqrt : Real.sqrt (energySeq b f ℓ) ≤ Real.sqrt (graphEnergy b f) :=
    Real.sqrt_le_sqrt (energySeq_le_graphEnergy hf ℓ)
  have hle : |f (toVertexStar b ℓ u) - f (toVertexStar b ℓ v)| ≤
      2 * (6 : ℝ) ^ ℓ * Real.sqrt (graphEnergy b f) :=
    habs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  calc
    (f (toVertexStar b ℓ u) - f (toVertexStar b ℓ v)) ^ 2 =
        |f (toVertexStar b ℓ u) - f (toVertexStar b ℓ v)| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * (6 : ℝ) ^ ℓ * Real.sqrt (graphEnergy b f)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = (2 * (6 : ℝ) ^ ℓ) ^ 2 * (Real.sqrt (graphEnergy b f)) ^ 2 := by ring
    _ = (2 * (6 : ℝ) ^ ℓ) ^ 2 * graphEnergy b f := by
        rw [Real.sq_sqrt hpos.le]

theorem resistanceDist_nonneg (b : ℕ) (p q : BDVertexStar b) :
    0 ≤ resistanceDist b p q := by
  unfold resistanceDist
  split_ifs with hpq hb
  · exact le_rfl
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨f, _, hpos, rfl⟩
    exact div_nonneg (sq_nonneg _) hpos.le
  · exact zero_le_one

theorem resistanceDist_eq_zero (b : ℕ) (p q : BDVertexStar b) :
    resistanceDist b p q = 0 ↔ p = q := by
  constructor
  · intro h0
    by_contra hpq
    unfold resistanceDist at h0
    classical
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h))] at h0
    split_ifs at h0 with hb
    · obtain ⟨r, hr, hrpos⟩ := resistanceSet_exists_pos hb hpq
      have hsup := le_csSup (resistanceSet_bddAbove hb p q) hr
      linarith
    · norm_num at h0
  · rintro rfl
    exact resistanceDist_self b p

/-- Fundamental resistance inequality (`eq:resistancemetric`):
$|f(p) - f(q)|^2 \le R(p, q) \mathcal{E}(f)$ for all $f \in \mathrm{dom}\,\mathcal{E}$. -/
theorem resistanceDist_spec {b : ℕ} (hb : 1 ≤ b) (p q : BDVertexStar b)
    {f : BDVertexStar b → ℝ} (hf : HasFiniteEnergy b f) :
    (f p - f q) ^ 2 ≤ resistanceDist b p q * graphEnergy b f := by
  by_cases hpq : p = q
  · subst hpq; simp [resistanceDist_self]
  · by_cases h0 : graphEnergy b f = 0
    · rcases (graphEnergy_eq_zero_iff_const hb hf).mp h0 with ⟨c, rfl⟩
      simp [h0]
    · have hpos : 0 < graphEnergy b f := lt_of_le_of_ne (graphEnergy_nonneg hb f) (Ne.symm h0)
      have hmem : (f p - f q) ^ 2 / graphEnergy b f ∈ resistanceSet b p q := ⟨f, hf, hpos, rfl⟩
      have hle : (f p - f q) ^ 2 / graphEnergy b f ≤ resistanceDist b p q := by
        unfold resistanceDist
        classical
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
        exact le_csSup (resistanceSet_bddAbove hb p q) hmem
      exact (div_le_iff₀ hpos).mp hle

private theorem continuous_graphEnergyLevel (b ℓ : ℕ) :
    Continuous (graphEnergyLevel b ℓ) := by
  have hfn : graphEnergyLevel b ℓ = fun f ↦
      (renormConst b) ^ (-(ℓ : ℤ)) * ∑ e : BDEdge b ℓ, (f (bdSrc b ℓ e) - f (bdDst b ℓ e)) ^ 2 :=
    funext fun f ↦ graphEnergyLevel_def b ℓ f
  rw [hfn]
  refine continuous_const.mul ?_
  induction (Finset.univ : Finset (BDEdge b ℓ)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert e s he ih =>
      simp only [Finset.sum_insert he]
      exact (((continuous_apply (bdSrc b ℓ e)).sub (continuous_apply (bdDst b ℓ e))).pow 2).add ih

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

private theorem clamp_sub_abs_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  have h1 : |min 1 x - min 1 y| ≤ |x - y| := by
    by_cases hx : 1 ≤ x <;> by_cases hy : 1 ≤ y
    · simp [min_eq_left hx, min_eq_left hy]
    · push Not at hy
      rw [min_eq_left hx, min_eq_right hy.le, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · push Not at hx
      rw [min_eq_right hx.le, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · push Not at hx hy
      rw [min_eq_right hx.le, min_eq_right hy.le]
  calc
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
      by_cases hx : 0 ≤ min 1 x <;> by_cases hy : 0 ≤ min 1 y
      · rw [max_eq_right hx, max_eq_right hy]
      · push Not at hy
        rw [max_eq_right hx, max_eq_left hy.le, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · push Not at hx
        rw [max_eq_left hx.le, max_eq_right hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · push Not at hx hy
        simp [max_eq_left hx.le, max_eq_left hy.le]
    _ ≤ |x - y| := h1

private theorem exists_level_potential {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ)
    {v w : BDVertex b ℓ} (hvw : v ≠ w) :
    ∃ ψ : BDVertex b ℓ → ℝ,
      ψ w = 0 ∧
      0 ≤ ψ v ∧
      (∀ u : BDVertex b ℓ, ψ u ≤ ψ v) ∧
      (∀ (m : ℕ) (hm : ℓ ≤ m) (g : BDVertex b m → ℝ),
        energyFormLevel b m (harmonicExtLe b ℓ m hm ψ) g =
          g (embedLe b ℓ m hm v) - g (embedLe b ℓ m hm w)) := by
  let g₀ : BDVertex b ℓ → ℝ := fun x ↦ if x = v then 1 else 0
  have hg₀v : g₀ v = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  have hg₀w : g₀ w = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hvw h.symm)
  let S : Set (BDVertex b ℓ → ℝ) :=
    { g | g v = 1 ∧ g w = 0 ∧ graphEnergyLevel b ℓ g ≤ graphEnergyLevel b ℓ g₀ }
  have hS_closed : IsClosed S :=
    (isClosed_eq (continuous_apply v) continuous_const).inter
      ((isClosed_eq (continuous_apply w) continuous_const).inter
        (isClosed_le (continuous_graphEnergyLevel b ℓ) continuous_const))
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨2 * (6 : ℝ) ^ ℓ * Real.sqrt (graphEnergyLevel b ℓ g₀), fun g hg ↦ ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
    have habs := vertex_abs_sub_le_energy hb ℓ g x w
    rw [hg.2.1, sub_zero] at habs
    exact habs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg.2.2) (by positivity))
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  obtain ⟨ϕ, hϕS, hϕmin⟩ := hS_compact.exists_isMinOn
    ⟨g₀, hg₀v, hg₀w, le_rfl⟩ (continuous_graphEnergyLevel b ℓ).continuousOn
  have hmin_all : ∀ g : BDVertex b ℓ → ℝ, g v = 1 → g w = 0 →
      graphEnergyLevel b ℓ ϕ ≤ graphEnergyLevel b ℓ g := by
    intro g hgv hgw
    by_cases hle : graphEnergyLevel b ℓ g ≤ graphEnergyLevel b ℓ g₀
    · exact hϕmin ⟨hgv, hgw, hle⟩
    · push Not at hle
      exact hϕS.2.2.trans hle.le
  have horth : ∀ h : BDVertex b ℓ → ℝ, h v = 0 → h w = 0 → energyFormLevel b ℓ ϕ h = 0 := by
    intro h hv hw
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * energyFormLevel b ℓ ϕ h + t ^ 2 * graphEnergyLevel b ℓ h := by
      intro t
      have hge := hmin_all (ϕ + t • h)
        (by simp [hϕS.1, hv]) (by simp [hϕS.2.1, hw])
      rw [graphEnergyLevel_add_smul] at hge
      linarith
    have hden : 0 < graphEnergyLevel b ℓ h + 1 := by
      linarith [graphEnergyLevel_nonneg hb ℓ h]
    let t := -(energyFormLevel b ℓ ϕ h) / (graphEnergyLevel b ℓ h + 1)
    have ht := hquad t
    have hsimp : 2 * t * energyFormLevel b ℓ ϕ h + t ^ 2 * graphEnergyLevel b ℓ h =
        -(energyFormLevel b ℓ ϕ h) ^ 2 * (graphEnergyLevel b ℓ h + 2) /
          (graphEnergyLevel b ℓ h + 1) ^ 2 := by
      dsimp only [t]
      field_simp [hden.ne']
      ring
    rw [hsimp, div_nonneg_iff] at ht
    have hpos_num : 0 < graphEnergyLevel b ℓ h + 2 := by linarith
    have hpos_den : 0 < (graphEnergyLevel b ℓ h + 1) ^ 2 := sq_pos_of_pos hden
    rcases ht with ⟨hnum, _⟩ | ⟨_, hden_le⟩
    · have hsq_le : (energyFormLevel b ℓ ϕ h) ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    · linarith
  have hrep0 : ∀ f : BDVertex b ℓ → ℝ,
      energyFormLevel b ℓ ϕ f = (f v - f w) * graphEnergyLevel b ℓ ϕ := by
    intro f
    let h := f - (f v - f w) • ϕ - Function.const (BDVertex b ℓ) (f w)
    have hv : h v = 0 := by simp [h, hϕS.1]
    have hw : h w = 0 := by simp [h, hϕS.2.1]
    have h0 := horth h hv hw
    have hexp : energyFormLevel b ℓ ϕ h =
        energyFormLevel b ℓ ϕ f - (f v - f w) * graphEnergyLevel b ℓ ϕ := by
      have hconst : energyFormLevel b ℓ ϕ (Function.const (BDVertex b ℓ) (f w)) = 0 := by
        simp [energyFormLevel_eq_sum]
      have hsub : f - (f v - f w) • ϕ - Function.const (BDVertex b ℓ) (f w) =
          f + (-((f v - f w)) • ϕ + (-1 : ℝ) • Function.const (BDVertex b ℓ) (f w)) := by
        ext x; simp; ring
      change energyFormLevel b ℓ ϕ (f - (f v - f w) • ϕ - Function.const (BDVertex b ℓ) (f w)) = _
      rw [hsub, energyFormLevel_symm, energyFormLevel_add_left, energyFormLevel_add_left,
        energyFormLevel_smul_left, energyFormLevel_smul_left, energyFormLevel_symm b ℓ ϕ f,
        energyFormLevel_self, energyFormLevel_symm b ℓ (Function.const (BDVertex b ℓ) (f w)) ϕ,
        hconst]
      ring
    linarith
  have hEpos : 0 < graphEnergyLevel b ℓ ϕ := by
    refine lt_of_le_of_ne (graphEnergyLevel_nonneg hb ℓ ϕ) fun h0 ↦ ?_
    rcases (graphEnergyLevel_eq_zero_iff_const hb ℓ ϕ).mp h0.symm with ⟨c, hc⟩
    have h1 : ϕ v = c := congrFun hc v
    have h2 : ϕ w = c := congrFun hc w
    linarith [hϕS.1, hϕS.2.1]
  have hle1 : ∀ u : BDVertex b ℓ, ϕ u ≤ 1 := by
    intro u
    let ϕ' : BDVertex b ℓ → ℝ := fun x ↦ max 0 (min 1 (ϕ x))
    have hϕ'v : ϕ' v = 1 := by simp [ϕ', hϕS.1]
    have hϕ'w : ϕ' w = 0 := by simp [ϕ', hϕS.2.1]
    have hE' : graphEnergyLevel b ℓ ϕ' ≤ graphEnergyLevel b ℓ ϕ := by
      rw [graphEnergyLevel_def, graphEnergyLevel_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_)
        (zpow_nonneg (renormConst_pos hb).le _)
      rw [← sq_abs (ϕ' _ - ϕ' _), ← sq_abs (ϕ _ - ϕ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clamp_sub_abs_le _ _) 2
    have hdiff0 : graphEnergyLevel b ℓ (ϕ - ϕ') = 0 := by
      have hsub : ϕ - ϕ' = ϕ + (-1 : ℝ) • ϕ' := by ext x; simp; ring
      have heq : graphEnergyLevel b ℓ (ϕ - ϕ') =
          graphEnergyLevel b ℓ ϕ - 2 * energyFormLevel b ℓ ϕ ϕ' + graphEnergyLevel b ℓ ϕ' := by
        rw [hsub, graphEnergyLevel_add_smul]
        ring
      rw [hrep0 ϕ', hϕ'v, hϕ'w] at heq
      linarith [graphEnergyLevel_nonneg hb ℓ (ϕ - ϕ')]
    rcases (graphEnergyLevel_eq_zero_iff_const hb ℓ (ϕ - ϕ')).mp hdiff0 with ⟨c, hc⟩
    have hcw : (ϕ - ϕ') w = c := congrFun hc w
    simp only [Pi.sub_apply, hϕS.2.1, hϕ'w, sub_self] at hcw
    have hcu : (ϕ - ϕ') u = 0 := hcw ▸ congrFun hc u
    have hu_eq : ϕ u = ϕ' u := sub_eq_zero.mp hcu
    rw [hu_eq]
    exact max_le zero_le_one (min_le_left 1 (ϕ u))
  let ψ := (graphEnergyLevel b ℓ ϕ)⁻¹ • ϕ
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · simp [ψ, hϕS.2.1]
  · simp only [ψ, Pi.smul_apply, hϕS.1, smul_eq_mul, mul_one]
    exact inv_nonneg.mpr hEpos.le
  · intro u
    simp only [ψ, Pi.smul_apply, hϕS.1, smul_eq_mul, mul_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hEpos.le) (hle1 u)
  · intro m hm g
    have hmin_m : ∀ h : BDVertex b m → ℝ,
        h (embedLe b ℓ m hm v) = 0 → h (embedLe b ℓ m hm w) = 0 →
        energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h = 0 := by
      intro h hv' hw'
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h +
          t ^ 2 * graphEnergyLevel b m h := by
        intro t
        let f₀ : BDVertex b ℓ → ℝ := fun x ↦ (harmonicExtLe b ℓ m hm ϕ + t • h) (embedLe b ℓ m hm x)
        have hf₀v : f₀ v = 1 := by
          simp [f₀, harmonicExtLe_embedLe, hϕS.1, hv']
        have hf₀w : f₀ w = 0 := by
          simp [f₀, harmonicExtLe_embedLe, hϕS.2.1, hw']
        have h1 := hmin_all f₀ hf₀v hf₀w
        have h2 := graphEnergyLevel_le_of_extends hb ℓ m hm f₀ (harmonicExtLe b ℓ m hm ϕ + t • h)
          fun _ ↦ rfl
        rw [← graphEnergyLevel_harmonicExtLe hb ℓ m hm ϕ] at h1
        rw [graphEnergyLevel_add_smul] at h2
        linarith [h1.trans h2]
      have hden : 0 < graphEnergyLevel b m h + 1 := by
        linarith [graphEnergyLevel_nonneg hb m h]
      let t := -(energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h) / (graphEnergyLevel b m h + 1)
      have ht := hquad t
      have hsimp : 2 * t * energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h +
          t ^ 2 * graphEnergyLevel b m h =
          -(energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h) ^ 2 *
            (graphEnergyLevel b m h + 2) / (graphEnergyLevel b m h + 1) ^ 2 := by
        dsimp only [t]
        field_simp [hden.ne']
        ring
      rw [hsimp, div_nonneg_iff] at ht
      have hpos_num : 0 < graphEnergyLevel b m h + 2 := by linarith
      have hpos_den : 0 < (graphEnergyLevel b m h + 1) ^ 2 := sq_pos_of_pos hden
      rcases ht with ⟨hnum, _⟩ | ⟨_, hden_le⟩
      · have hsq_le : (energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h) ^ 2 ≤ 0 := by nlinarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
      · linarith
    have hlin : harmonicExtLe b ℓ m hm ψ =
        (graphEnergyLevel b ℓ ϕ)⁻¹ • harmonicExtLe b ℓ m hm ϕ := by
      have hdiff : graphEnergyLevel b m
          (harmonicExtLe b ℓ m hm ψ -
            (graphEnergyLevel b ℓ ϕ)⁻¹ • harmonicExtLe b ℓ m hm ϕ) = 0 := by
        have hsub : harmonicExtLe b ℓ m hm ψ -
            (graphEnergyLevel b ℓ ϕ)⁻¹ • harmonicExtLe b ℓ m hm ϕ =
            harmonicExtLe b ℓ m hm ψ +
              (-((graphEnergyLevel b ℓ ϕ)⁻¹)) • harmonicExtLe b ℓ m hm ϕ := by
          ext x; simp; ring
        rw [hsub, graphEnergyLevel_add_smul, graphEnergyLevel_harmonicExtLe hb ℓ m hm ψ,
          graphEnergyLevel_harmonicExtLe hb ℓ m hm ϕ]
        have hcross : energyFormLevel b m (harmonicExtLe b ℓ m hm ψ)
            (harmonicExtLe b ℓ m hm ϕ) = 1 := by
          have h0 := hmin_m (harmonicExtLe b ℓ m hm ψ - ψ v • harmonicExtLe b ℓ m hm ϕ)
            (by simp [harmonicExtLe_embedLe, hϕS.1])
            (by simp [harmonicExtLe_embedLe, hϕS.2.1, ψ])
          have hsub2 : harmonicExtLe b ℓ m hm ψ - ψ v • harmonicExtLe b ℓ m hm ϕ =
              harmonicExtLe b ℓ m hm ψ + (-ψ v) • harmonicExtLe b ℓ m hm ϕ := by
            ext x; simp; ring
          rw [hsub2, energyFormLevel_symm, energyFormLevel_add_left, energyFormLevel_smul_left,
            energyFormLevel_self, graphEnergyLevel_harmonicExtLe hb ℓ m hm ϕ] at h0
          simp only [ψ, Pi.smul_apply, hϕS.1, smul_eq_mul, mul_one] at h0
          have : (graphEnergyLevel b ℓ ϕ)⁻¹ * graphEnergyLevel b ℓ ϕ = 1 :=
            inv_mul_cancel₀ hEpos.ne'
          change energyFormLevel b m (harmonicExtLe b ℓ m hm ((graphEnergyLevel b ℓ ϕ)⁻¹ • ϕ))
            (harmonicExtLe b ℓ m hm ϕ) = 1
          linarith
        have hEψ : graphEnergyLevel b ℓ ψ = (graphEnergyLevel b ℓ ϕ)⁻¹ := by
          have : ψ = (graphEnergyLevel b ℓ ϕ)⁻¹ • ϕ := rfl
          rw [this, ← energyFormLevel_self, energyFormLevel_smul_left, energyFormLevel_symm,
            energyFormLevel_smul_left, energyFormLevel_self]
          have : (graphEnergyLevel b ℓ ϕ)⁻¹ * graphEnergyLevel b ℓ ϕ = 1 :=
            inv_mul_cancel₀ hEpos.ne'
          calc
            (graphEnergyLevel b ℓ ϕ)⁻¹ * ((graphEnergyLevel b ℓ ϕ)⁻¹ * graphEnergyLevel b ℓ ϕ) =
                (graphEnergyLevel b ℓ ϕ)⁻¹ * 1 := by rw [this]
            _ = (graphEnergyLevel b ℓ ϕ)⁻¹ := mul_one _
        rw [hEψ, hcross]
        field_simp [hEpos.ne']
        ring
      rcases (graphEnergyLevel_eq_zero_iff_const hb m _).mp hdiff with ⟨c, hc⟩
      have hcw := congrFun hc (embedLe b ℓ m hm w)
      simp only [Pi.sub_apply, Pi.smul_apply, harmonicExtLe_embedLe, hϕS.2.1, ψ,
        smul_eq_mul, sub_self] at hcw
      ext x
      have hcx := hcw ▸ congrFun hc x
      exact sub_eq_zero.mp hcx
    rw [hlin, energyFormLevel_smul_left]
    let h := g - (g (embedLe b ℓ m hm v) - g (embedLe b ℓ m hm w)) • harmonicExtLe b ℓ m hm ϕ -
      Function.const (BDVertex b m) (g (embedLe b ℓ m hm w))
    have hv' : h (embedLe b ℓ m hm v) = 0 := by simp [h, harmonicExtLe_embedLe, hϕS.1]
    have hw' : h (embedLe b ℓ m hm w) = 0 := by simp [h, harmonicExtLe_embedLe, hϕS.2.1]
    have h0 := hmin_m h hv' hw'
    have hexp : energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) h =
        energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) g -
          (g (embedLe b ℓ m hm v) - g (embedLe b ℓ m hm w)) * graphEnergyLevel b ℓ ϕ := by
      have hconst : energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ)
          (Function.const (BDVertex b m) (g (embedLe b ℓ m hm w))) = 0 := by
        simp [energyFormLevel_eq_sum]
      have hsub : h = g + (-((g (embedLe b ℓ m hm v) - g (embedLe b ℓ m hm w))) •
          harmonicExtLe b ℓ m hm ϕ +
          (-1 : ℝ) • Function.const (BDVertex b m) (g (embedLe b ℓ m hm w))) := by
        ext x; simp [h]; ring
      rw [hsub, energyFormLevel_symm, energyFormLevel_add_left, energyFormLevel_add_left,
        energyFormLevel_smul_left, energyFormLevel_smul_left, energyFormLevel_symm b _ g,
        energyFormLevel_self, graphEnergyLevel_harmonicExtLe hb ℓ m hm ϕ,
        energyFormLevel_symm b _ (Function.const _ _), hconst]
      ring
    have hrep_m : energyFormLevel b m (harmonicExtLe b ℓ m hm ϕ) g =
        (g (embedLe b ℓ m hm v) - g (embedLe b ℓ m hm w)) * graphEnergyLevel b ℓ ϕ := by
      linarith
    rw [hrep_m]
    field_simp [hEpos.ne']

/-- Triangle inequality for the resistance metric $R(p, z) \le R(p, q) + R(q, z)$
(Proposition 2.4). -/
theorem resistanceDist_triangle (b : ℕ) (p q z : BDVertexStar b) :
    resistanceDist b p z ≤ resistanceDist b p q + resistanceDist b q z := by
  by_cases hpq : p = q
  · subst hpq; simp [resistanceDist_self]
  by_cases hqz : q = z
  · subst hqz; simp [resistanceDist_self]
  by_cases hpz : p = z
  · subst hpz
    rw [resistanceDist_self]
    exact add_nonneg (resistanceDist_nonneg b p q) (resistanceDist_nonneg b q p)
  by_cases hb : 1 ≤ b
  · refine Quotient.inductionOn₃ p q z (fun ⟨ℓ₁, u₁⟩ ⟨ℓ₂, v₁⟩ ⟨ℓ₃, w₁⟩ hpq hqz hpz ↦ ?_)
      hpq hqz hpz
    let ℓ := max ℓ₁ (max ℓ₂ ℓ₃)
    let u := embedLe b ℓ₁ ℓ (le_max_left ℓ₁ _) u₁
    let v := embedLe b ℓ₂ ℓ ((le_max_left ℓ₂ ℓ₃).trans (le_max_right ℓ₁ _)) v₁
    let w := embedLe b ℓ₃ ℓ ((le_max_right ℓ₂ ℓ₃).trans (le_max_right ℓ₁ _)) w₁
    have hp : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₁, u₁⟩ = toVertexStar b ℓ u :=
      (toVertexStar_embedLe b ℓ₁ ℓ _ u₁).symm
    have hq : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₂, v₁⟩ = toVertexStar b ℓ v :=
      (toVertexStar_embedLe b ℓ₂ ℓ _ v₁).symm
    have hz : Quotient.mk (bdVertexStarSetoid b) ⟨ℓ₃, w₁⟩ = toVertexStar b ℓ w :=
      (toVertexStar_embedLe b ℓ₃ ℓ _ w₁).symm
    rw [hp, hq, hz]
    have huv : u ≠ v := fun h ↦ hpq (hp.trans ((congrArg (toVertexStar b ℓ) h).trans hq.symm))
    have hvw : v ≠ w := fun h ↦ hqz (hq.trans ((congrArg (toVertexStar b ℓ) h).trans hz.symm))
    have huw : u ≠ w := fun h ↦ hpz (hp.trans ((congrArg (toVertexStar b ℓ) h).trans hz.symm))
    obtain ⟨ψ₁, hψ₁w, _, hψ₁le, hψ₁rep⟩ := exists_level_potential hb ℓ huv
    obtain ⟨ψ₂, hψ₂w, _, hψ₂le, hψ₂rep⟩ := exists_level_potential hb ℓ hvw
    have hR₁ : ψ₁ u ≤ resistanceDist b (toVertexStar b ℓ u) (toVertexStar b ℓ v) := by
      have hE₁ : graphEnergyLevel b ℓ ψ₁ = ψ₁ u := by
        have hrep := hψ₁rep ℓ (le_refl ℓ) ψ₁
        simp only [harmonicExtLe_refl, embedLe_refl] at hrep
        rw [← energyFormLevel_self, hrep, hψ₁w, sub_zero]
      have hpos₁ : 0 < ψ₁ u := by
        refine lt_of_le_of_ne (by linarith [hψ₁le u]) fun h0 ↦ ?_
        have hE0 : graphEnergyLevel b ℓ ψ₁ = 0 := by linarith
        rcases (graphEnergyLevel_eq_zero_iff_const hb ℓ ψ₁).mp hE0 with ⟨c, hc⟩
        have hrep0 := hψ₁rep ℓ (le_refl ℓ) (fun x ↦ if x = u then 1 else 0)
        have hvu : (if v = u then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (huv h.symm)
        simp only [harmonicExtLe_refl, embedLe_refl, hvu, hc, energyFormLevel_eq_sum]
          at hrep0
        norm_num at hrep0
      have hmem : (harmonicExtStar b ℓ ψ₁ (toVertexStar b ℓ u) -
          harmonicExtStar b ℓ ψ₁ (toVertexStar b ℓ v)) ^ 2 /
          graphEnergy b (harmonicExtStar b ℓ ψ₁) ∈
          resistanceSet b (toVertexStar b ℓ u) (toVertexStar b ℓ v) := by
        refine ⟨harmonicExtStar b ℓ ψ₁, (graphEnergy_harmonicExtStar hb ℓ ψ₁).1, ?_, rfl⟩
        rw [(graphEnergy_harmonicExtStar hb ℓ ψ₁).2, hE₁]
        exact hpos₁
      have hsup : (harmonicExtStar b ℓ ψ₁ (toVertexStar b ℓ u) -
          harmonicExtStar b ℓ ψ₁ (toVertexStar b ℓ v)) ^ 2 /
          graphEnergy b (harmonicExtStar b ℓ ψ₁) ≤
          resistanceDist b (toVertexStar b ℓ u) (toVertexStar b ℓ v) := by
        unfold resistanceDist
        classical
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq (hp.trans (h.trans hq.symm)))),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
        exact le_csSup (resistanceSet_bddAbove hb _ _) hmem
      rw [(graphEnergy_harmonicExtStar hb ℓ ψ₁).2, hE₁, harmonicExtStar_toVertexStar,
        harmonicExtStar_toVertexStar, hψ₁w, sub_zero, sq, mul_div_cancel_right₀ _ hpos₁.ne']
        at hsup
      exact hsup
    have hR₂ : ψ₂ v ≤ resistanceDist b (toVertexStar b ℓ v) (toVertexStar b ℓ w) := by
      have hE₂ : graphEnergyLevel b ℓ ψ₂ = ψ₂ v := by
        have hrep := hψ₂rep ℓ (le_refl ℓ) ψ₂
        simp only [harmonicExtLe_refl, embedLe_refl] at hrep
        rw [← energyFormLevel_self, hrep, hψ₂w, sub_zero]
      have hpos₂ : 0 < ψ₂ v := by
        refine lt_of_le_of_ne (by linarith [hψ₂le v]) fun h0 ↦ ?_
        have hE0 : graphEnergyLevel b ℓ ψ₂ = 0 := by linarith
        rcases (graphEnergyLevel_eq_zero_iff_const hb ℓ ψ₂).mp hE0 with ⟨c, hc⟩
        have hrep0 := hψ₂rep ℓ (le_refl ℓ) (fun x ↦ if x = v then 1 else 0)
        have hwv : (if w = v then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hvw h.symm)
        simp only [harmonicExtLe_refl, embedLe_refl, hwv, hc, energyFormLevel_eq_sum]
          at hrep0
        norm_num at hrep0
      have hmem : (harmonicExtStar b ℓ ψ₂ (toVertexStar b ℓ v) -
          harmonicExtStar b ℓ ψ₂ (toVertexStar b ℓ w)) ^ 2 /
          graphEnergy b (harmonicExtStar b ℓ ψ₂) ∈
          resistanceSet b (toVertexStar b ℓ v) (toVertexStar b ℓ w) := by
        refine ⟨harmonicExtStar b ℓ ψ₂, (graphEnergy_harmonicExtStar hb ℓ ψ₂).1, ?_, rfl⟩
        rw [(graphEnergy_harmonicExtStar hb ℓ ψ₂).2, hE₂]
        exact hpos₂
      have hsup : (harmonicExtStar b ℓ ψ₂ (toVertexStar b ℓ v) -
          harmonicExtStar b ℓ ψ₂ (toVertexStar b ℓ w)) ^ 2 /
          graphEnergy b (harmonicExtStar b ℓ ψ₂) ≤
          resistanceDist b (toVertexStar b ℓ v) (toVertexStar b ℓ w) := by
        unfold resistanceDist
        classical
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hqz (hq.trans (h.trans hz.symm)))),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
        exact le_csSup (resistanceSet_bddAbove hb _ _) hmem
      rw [(graphEnergy_harmonicExtStar hb ℓ ψ₂).2, hE₂, harmonicExtStar_toVertexStar,
        harmonicExtStar_toVertexStar, hψ₂w, sub_zero, sq, mul_div_cancel_right₀ _ hpos₂.ne']
        at hsup
      exact hsup
    have hEsum : graphEnergyLevel b ℓ (ψ₁ + ψ₂) ≤
        resistanceDist b (toVertexStar b ℓ u) (toVertexStar b ℓ v) +
          resistanceDist b (toVertexStar b ℓ v) (toVertexStar b ℓ w) := by
      have h1 : energyFormLevel b ℓ ψ₁ ψ₁ = ψ₁ u := by
        have hrep := hψ₁rep ℓ (le_refl ℓ) ψ₁
        simp only [harmonicExtLe_refl, embedLe_refl] at hrep
        rw [hrep, hψ₁w, sub_zero]
      have h2 : energyFormLevel b ℓ ψ₂ ψ₂ = ψ₂ v := by
        have hrep := hψ₂rep ℓ (le_refl ℓ) ψ₂
        simp only [harmonicExtLe_refl, embedLe_refl] at hrep
        rw [hrep, hψ₂w, sub_zero]
      have h12 : energyFormLevel b ℓ ψ₁ ψ₂ = ψ₂ u - ψ₂ v := by
        have hrep := hψ₁rep ℓ (le_refl ℓ) ψ₂
        simp only [harmonicExtLe_refl, embedLe_refl] at hrep
        exact hrep
      have hexp : graphEnergyLevel b ℓ (ψ₁ + ψ₂) =
          energyFormLevel b ℓ ψ₁ ψ₁ + 2 * energyFormLevel b ℓ ψ₁ ψ₂ +
            energyFormLevel b ℓ ψ₂ ψ₂ := by
        rw [← energyFormLevel_self,
          energyFormLevel_add_left,
          energyFormLevel_symm b ℓ ψ₁ (ψ₁ + ψ₂), energyFormLevel_symm b ℓ ψ₂ (ψ₁ + ψ₂),
          energyFormLevel_add_left, energyFormLevel_add_left,
          energyFormLevel_symm b ℓ ψ₁ ψ₂]
        ring
      rw [hexp, h1, h2, h12]
      linarith [hψ₂le u]
    unfold resistanceDist
    classical
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpz (hp.trans (h.trans hz.symm)))),
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
    refine csSup_le (resistanceSet_nonempty hb (fun h ↦ hpz (hp.trans (h.trans hz.symm)))) ?_
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [div_le_iff₀ hpos]
    have hrep_f : energyFormLevel b ℓ (ψ₁ + ψ₂) (f ∘ toVertexStar b ℓ) =
        f (toVertexStar b ℓ u) - f (toVertexStar b ℓ w) := by
      have hrep1 := hψ₁rep ℓ (le_refl ℓ) (f ∘ toVertexStar b ℓ)
      have hrep2 := hψ₂rep ℓ (le_refl ℓ) (f ∘ toVertexStar b ℓ)
      simp only [harmonicExtLe_refl, embedLe_refl, Function.comp_apply] at hrep1 hrep2
      rw [energyFormLevel_add_left, hrep1, hrep2]
      ring
    have hcs : (energyFormLevel b ℓ (ψ₁ + ψ₂) (f ∘ toVertexStar b ℓ)) ^ 2 ≤
        graphEnergyLevel b ℓ (ψ₁ + ψ₂) * energySeq b f ℓ := by
      rw [energyFormLevel_eq_sum]
      rw [energySeq_def, graphEnergyLevel_def, graphEnergyLevel_def]
      have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
      have hsum_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BDEdge b ℓ))
        (fun e ↦ (ψ₁ + ψ₂) (bdSrc b ℓ e) - (ψ₁ + ψ₂) (bdDst b ℓ e))
        (fun e ↦ (f ∘ toVertexStar b ℓ) (bdSrc b ℓ e) - (f ∘ toVertexStar b ℓ) (bdDst b ℓ e))
      calc
        ((renormConst b) ^ (-(ℓ : ℤ)) *
            ∑ e : BDEdge b ℓ,
              ((ψ₁ + ψ₂) (bdSrc b ℓ e) - (ψ₁ + ψ₂) (bdDst b ℓ e)) *
                ((f ∘ toVertexStar b ℓ) (bdSrc b ℓ e) -
                  (f ∘ toVertexStar b ℓ) (bdDst b ℓ e))) ^ 2 =
          ((renormConst b) ^ (-(ℓ : ℤ))) ^ 2 *
            (∑ e : BDEdge b ℓ,
              ((ψ₁ + ψ₂) (bdSrc b ℓ e) - (ψ₁ + ψ₂) (bdDst b ℓ e)) *
                ((f ∘ toVertexStar b ℓ) (bdSrc b ℓ e) -
                  (f ∘ toVertexStar b ℓ) (bdDst b ℓ e))) ^ 2 := by ring
        _ ≤ ((renormConst b) ^ (-(ℓ : ℤ))) ^ 2 *
              ((∑ e : BDEdge b ℓ,
                  ((ψ₁ + ψ₂) (bdSrc b ℓ e) - (ψ₁ + ψ₂) (bdDst b ℓ e)) ^ 2) *
                (∑ e : BDEdge b ℓ,
                  ((f ∘ toVertexStar b ℓ) (bdSrc b ℓ e) -
                    (f ∘ toVertexStar b ℓ) (bdDst b ℓ e)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
        _ = ((renormConst b) ^ (-(ℓ : ℤ)) *
              ∑ e : BDEdge b ℓ,
                ((ψ₁ + ψ₂) (bdSrc b ℓ e) - (ψ₁ + ψ₂) (bdDst b ℓ e)) ^ 2) *
            ((renormConst b) ^ (-(ℓ : ℤ)) *
              ∑ e : BDEdge b ℓ,
                ((f ∘ toVertexStar b ℓ) (bdSrc b ℓ e) -
                  (f ∘ toVertexStar b ℓ) (bdDst b ℓ e)) ^ 2) := by ring
    rw [hrep_f] at hcs
    calc
      (f (toVertexStar b ℓ u) - f (toVertexStar b ℓ w)) ^ 2 ≤
          graphEnergyLevel b ℓ (ψ₁ + ψ₂) * energySeq b f ℓ := hcs
      _ ≤ (resistanceDist b (toVertexStar b ℓ u) (toVertexStar b ℓ v) +
            resistanceDist b (toVertexStar b ℓ v) (toVertexStar b ℓ w)) *
          graphEnergy b f :=
          mul_le_mul hEsum (energySeq_le_graphEnergy hf ℓ)
            (graphEnergyLevel_nonneg hb ℓ _)
            (add_nonneg (resistanceDist_nonneg b _ _) (resistanceDist_nonneg b _ _))
  · unfold resistanceDist
    classical
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpz h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hqz h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h))]
    norm_num

/-- Metric space structure on $V_*$ induced by the resistance metric $R(p, q)$
(Proposition 2.4). -/
instance instMetricSpaceBDVertexStar (b : ℕ) : MetricSpace (BDVertexStar b) where
  dist := resistanceDist b
  dist_self := resistanceDist_self b
  dist_comm := resistanceDist_comm b
  dist_triangle := resistanceDist_triangle b
  eq_of_dist_eq_zero h := (resistanceDist_eq_zero b _ _).mp h

/-- Contraction bound $R(F_i(p), F_i(q)) \le r \, R(p, q)$ for every cell map
$F_i : V_* \to V_*$. -/
theorem resistanceDist_cellMapStar_le {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    (p q : BDVertexStar b) :
    resistanceDist b (cellMapStar b i p) (cellMapStar b i q) ≤
      renormConst b * resistanceDist b p q := by
  by_cases h : cellMapStar b i p = cellMapStar b i q
  · rw [h, resistanceDist_self]
    exact mul_nonneg (renormConst_pos hb).le (resistanceDist_nonneg b p q)
  · unfold resistanceDist
    classical
    rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')),
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hb))]
    refine csSup_le (resistanceSet_nonempty hb h) ?_
    rintro _ ⟨f, hf, hpos, rfl⟩
    obtain ⟨hf', hE'⟩ := graphEnergy_cellMapStar_le hb i hf
    have hspec := resistanceDist_spec hb p q hf'
    have hcalc : (f (cellMapStar b i p) - f (cellMapStar b i q)) ^ 2 ≤
        (renormConst b * resistanceDist b p q) * graphEnergy b f := by
      calc
        (f (cellMapStar b i p) - f (cellMapStar b i q)) ^ 2 =
            ((f ∘ cellMapStar b i) p - (f ∘ cellMapStar b i) q) ^ 2 := rfl
        _ ≤ resistanceDist b p q * graphEnergy b (f ∘ cellMapStar b i) := hspec
        _ ≤ resistanceDist b p q * (renormConst b * graphEnergy b f) :=
            mul_le_mul_of_nonneg_left hE' (resistanceDist_nonneg b p q)
        _ = (renormConst b * resistanceDist b p q) * graphEnergy b f := by ring
    exact (div_le_iff₀ hpos).mpr hcalc

/-- The bubble-diamond fractal $K_b$ with branching parameter $b$, defined as the completion of
$V_*$ with respect to the resistance metric $R$ (`def:bdf`). -/
abbrev BubbleDiamondFractal (b : ℕ) : Type :=
  UniformSpace.Completion (BDVertexStar b)

/-- Left boundary point $q_1 \in K_b$. -/
def q1Fractal (b : ℕ) : BubbleDiamondFractal b :=
  (q1Star b : BubbleDiamondFractal b)

theorem q1Fractal_def (b : ℕ) :
    q1Fractal b = (q1Star b : BubbleDiamondFractal b) := rfl

/-- Right boundary point $q_2 \in K_b$. -/
def q2Fractal (b : ℕ) : BubbleDiamondFractal b :=
  (q2Star b : BubbleDiamondFractal b)

theorem q2Fractal_def (b : ℕ) :
    q2Fractal b = (q2Star b : BubbleDiamondFractal b) := rfl

theorem cellMapStar_lipschitz {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2)) :
    LipschitzWith ⟨renormConst b, (renormConst_pos hb).le⟩ (cellMapStar b i) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  exact resistanceDist_cellMapStar_le hb i p q

/-- Continuous self-similar cell map $\overline{F}_i : K_b \to K_b$ extending
$F_i : V_* \to V_*$. -/
def fractalCellMap (b : ℕ) (i : Fin (b + 2)) :
    BubbleDiamondFractal b → BubbleDiamondFractal b :=
  UniformSpace.Completion.map (cellMapStar b i)

theorem fractalCellMap_def (b : ℕ) (i : Fin (b + 2)) :
    fractalCellMap b i = UniformSpace.Completion.map (cellMapStar b i) := rfl

theorem fractalCellMap_coe {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2)) (p : BDVertexStar b) :
    fractalCellMap b i (p : BubbleDiamondFractal b) =
      (cellMapStar b i p : BubbleDiamondFractal b) :=
  UniformSpace.Completion.map_coe (cellMapStar_lipschitz hb i).uniformContinuous p

theorem fractalCellMap_lipschitz {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2)) :
    LipschitzWith ⟨renormConst b, (renormConst_pos hb).le⟩ (fractalCellMap b i) :=
  (cellMapStar_lipschitz hb i).completion_map

end Papers.arxiv_2411_16881
