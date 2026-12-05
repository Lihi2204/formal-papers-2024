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

public import Papers.arxiv_2411_16881.GreenDirichlet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function and Dirichlet Solver on $K_b$

This module formalizes Definition `def:greensfunction` and Proposition 2.11 of Axinn, Osborne,
Okoudjou, Rigatti, and Shi (`arXiv:2411.16881`):

- **Continuous Green's function** (`greenLevelKernel`, `greenFunction`, `continuous_greenFunction`,
  `greenFunction_symm`, `greenFunction_nonneg`, Definition `def:greensfunction`):
  $G(p, q) = \sum_{m=0}^\infty G_{\mathrm{level}}(m; p, q)$ as a jointly continuous, symmetric,
  nonnegative kernel on $K_b \times K_b$ vanishing on $\partial K_b = \{q_1, q_2\}$.
- **Green integral operator** (`greenOperator`, `greenOperator_symm`, `greenOperator_l2_bound`,
  `greenL2NormSq`, `greenL2Norm`): self-adjointness and Hilbert-Schmidt $L^2(\mu)$ bound
  $\|G_{\mathrm{op}} f\|_{L^2(\mu)} \le \|G\|_2 \|f\|_{L^2(\mu)}$.
- **Dirichlet problem uniqueness** (`dirichlet_unique`, Proposition 2.11): if $\Delta u = \Delta v$
  and $u, v$ agree at $q_1$ and $q_2$, then $u = v$ everywhere on $K_b$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_integral_of_continuous {b : ℕ} (hb : 1 ≤ b)
    {K : BubbleDiamondFractal b × BubbleDiamondFractal b → ℝ} (hK : Continuous K) :
    Continuous (fun p : BubbleDiamondFractal b ↦
      ∫ q, K (p, q) ∂(selfSimilarMeasure b)) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hunif : UniformContinuous K := CompactSpace.uniformContinuous_of_continuous hK
  rw [Metric.continuous_iff]
  intro p ε hε
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun p' hp' ↦ ?_⟩
  rw [Real.dist_eq]
  have hint1 : Integrable (fun q ↦ K (p', q)) (selfSimilarMeasure b) :=
    (hK.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun q ↦ K (p, q)) (selfSimilarMeasure b) :=
    (hK.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub : ∫ q, K (p', q) ∂(selfSimilarMeasure b) - ∫ q, K (p, q) ∂(selfSimilarMeasure b) =
      ∫ q, (K (p', q) - K (p, q)) ∂(selfSimilarMeasure b) :=
    (integral_sub hint1 hint2).symm
  rw [hsub]
  have habs : |∫ q, (K (p', q) - K (p, q)) ∂(selfSimilarMeasure b)| ≤
      ∫ q, (ε / 2) ∂(selfSimilarMeasure b) := by
    refine abs_integral_le_integral_abs.trans (integral_mono (hint1.sub hint2).abs
      (integrable_const _) fun q ↦ ?_)
    have hd : dist (p', q) (p, q) < δ := by
      simpa [Prod.dist_eq] using hp'
    exact (hδ hd).le
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at habs
  linarith

/-! ### Partition of Unity and Boundedness of Tent Functions -/

private theorem harmonicExtLe_const (b ℓ : ℕ) :
    (k : ℕ) → (hk : ℓ ≤ k) → (c : ℝ) → (u : BDVertex b k) →
      harmonicExtLe b ℓ k hk (fun _ ↦ c) u = c
  | 0, hk, c, u => by
      obtain rfl : ℓ = 0 := Nat.le_zero.mp hk
      rfl
  | k + 1, hk, c, u => by
      by_cases hk' : ℓ ≤ k
      · rw [harmonicExtLe_succ_right b ℓ k hk' hk]
        have hfun : harmonicExtLe b ℓ k hk' (fun _ ↦ c) = fun _ ↦ c :=
          funext (harmonicExtLe_const b ℓ k hk' c)
        rw [hfun]
        exact cellHarmonicExt_const b k c u
      · obtain rfl : ℓ = k + 1 := by omega
        simp

private theorem harmonicExtLe_add' (b ℓ : ℕ) :
    (k : ℕ) → (hk : ℓ ≤ k) → (f g : BDVertex b ℓ → ℝ) → (u : BDVertex b k) →
      harmonicExtLe b ℓ k hk (f + g) u =
        harmonicExtLe b ℓ k hk f u + harmonicExtLe b ℓ k hk g u
  | 0, hk, f, g, u => by
      obtain rfl : ℓ = 0 := Nat.le_zero.mp hk
      rfl
  | k + 1, hk, f, g, u => by
      by_cases hk' : ℓ ≤ k
      · rw [harmonicExtLe_succ_right b ℓ k hk' hk,
          harmonicExtLe_succ_right b ℓ k hk' hk,
          harmonicExtLe_succ_right b ℓ k hk' hk]
        have hfun : harmonicExtLe b ℓ k hk' (f + g) =
            harmonicExtLe b ℓ k hk' f + harmonicExtLe b ℓ k hk' g :=
          funext (harmonicExtLe_add' b ℓ k hk' f g)
        rw [hfun]
        exact cellHarmonicExt_add b k _ _ u
      · obtain rfl : ℓ = k + 1 := by omega
        simp

private theorem harmonicExtLe_sum {ι : Type*} (b ℓ k : ℕ) (hk : ℓ ≤ k)
    (s : Finset ι) (f : ι → BDVertex b ℓ → ℝ) (u : BDVertex b k) :
    ∑ i ∈ s, harmonicExtLe b ℓ k hk (f i) u =
      harmonicExtLe b ℓ k hk (fun y ↦ ∑ i ∈ s, f i y) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (harmonicExtLe_const b ℓ k hk 0 u).symm
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [ih]
      have hadd_f : (fun y ↦ f a y + ∑ i ∈ s, f i y) =
          f a + fun y ↦ ∑ i ∈ s, f i y := rfl
      rw [hadd_f, harmonicExtLe_add']

/-- Level-$\ell$ tent functions form a partition of unity on $K_b$:
$\sum_{z \in V_\ell} \psi_z^{(\ell)}(p) = 1$. -/
theorem sum_tentFunction_eq_one {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) (p : BubbleDiamondFractal b) :
    ∑ z : BDVertex b ℓ, tentFunction b ℓ z p = 1 := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcont : Continuous (fun y : BubbleDiamondFractal b ↦
      ∑ z : BDVertex b ℓ, tentFunction b ℓ z y) :=
    continuous_finset_sum' _ _ fun z _ ↦ tentFunction_continuous b ℓ z
  refine congrFun (hdense.equalizer hcont continuous_const (funext fun q ↦ ?_)) p
  dsimp only [Function.comp_apply]
  have hsum_star : ∀ v : BDVertexStar b,
      ∑ z : BDVertex b ℓ, harmonicExtStar b ℓ (fun y ↦ if y = z then 1 else 0) v = 1 := by
    intro v
    refine Quotient.inductionOn v fun ⟨m, w⟩ ↦ ?_
    change ∑ z : BDVertex b ℓ,
      harmonicExtStar b ℓ (fun y ↦ if y = z then 1 else 0) (toVertexStar b m w) = 1
    by_cases hle : ℓ ≤ m
    · have hcomp : ∀ z : BDVertex b ℓ,
          harmonicExtStar b ℓ (fun y ↦ if y = z then 1 else 0) (toVertexStar b m w) =
            harmonicExtLe b ℓ m hle (fun y ↦ if y = z then 1 else 0) w := fun z ↦
        congrFun (harmonicExtStar_toVertexStar_ge b ℓ m hle _) w
      simp_rw [hcomp]
      rw [harmonicExtLe_sum b ℓ m hle Finset.univ (fun z y ↦ if y = z then 1 else 0) w]
      have hone : (fun y : BDVertex b ℓ ↦ ∑ z : BDVertex b ℓ, if y = z then (1 : ℝ) else 0) =
          fun _ ↦ 1 := by
        ext y; simp
      rw [hone]
      exact harmonicExtLe_const b ℓ m hle 1 w
    · have hlt : m ≤ ℓ := by omega
      rw [← toVertexStar_embedLe b m ℓ hlt w]
      simp_rw [harmonicExtStar_toVertexStar]
      simp
  simp only [tentFunction_def, extendFractal_coe hb (graphEnergy_harmonicExtStar hb ℓ _).1]
  exact hsum_star q

/-- Every tent function $\psi_z^{(\ell)}$ is bounded above by $1$ on $K_b$. -/
theorem tentFunction_le_one {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) (z : BDVertex b ℓ)
    (p : BubbleDiamondFractal b) :
    tentFunction b ℓ z p ≤ 1 := by
  have hsum := sum_tentFunction_eq_one hb ℓ p
  have hle : tentFunction b ℓ z p ≤ ∑ x : BDVertex b ℓ, tentFunction b ℓ x p :=
    Finset.single_le_sum (fun x _ ↦ tentFunction_nonneg hb ℓ x p) (Finset.mem_univ z)
  linarith

/-! ### Cell Interior Vertices and Continuous Green's Function (`def:greensfunction`) -/

/-- Image of a level-`1` vertex under an `m`-letter cell word `w : Fin m → Fin (b + 2)`. -/
def cellWordVertex (b : ℕ) : (m : ℕ) → (Fin m → Fin (b + 2)) → BDVertex b 1 → BDVertex b (m + 1)
  | 0, _, v => v
  | k + 1, w, v => cellMap b (k + 1) (w 0) (cellWordVertex b k (Fin.tail w) v)

theorem cellWordVertex_zero (b : ℕ) (w : Fin 0 → Fin (b + 2)) (v : BDVertex b 1) :
    cellWordVertex b 0 w v = v := rfl

theorem cellWordVertex_succ (b k : ℕ) (w : Fin (k + 1) → Fin (b + 2)) (v : BDVertex b 1) :
    cellWordVertex b (k + 1) w v =
      cellMap b (k + 1) (w 0) (cellWordVertex b k (Fin.tail w) v) := rfl

private theorem cellWordVertex_ne_q1 (b : ℕ) :
    (m : ℕ) → (w : Fin m → Fin (b + 2)) → {v : BDVertex b 1} →
      v ≠ q1Vertex b 1 → v ≠ q2Vertex b 1 →
      cellWordVertex b m w v ≠ q1Vertex b (m + 1)
  | 0, _, _, hv1, _ => hv1
  | k + 1, w, v, hv1, hv2 => by
      intro h
      have hrel : GlueRel b (q1Vertex b (k + 1)) (q2Vertex b (k + 1))
          (w 0, cellWordVertex b k (Fin.tail w) v) (⟨b, by omega⟩, q1Vertex b (k + 1)) :=
        Quotient.exact h
      rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
      · exact cellWordVertex_ne_q1 b k (Fin.tail w) hv1 hv2 (congrArg Prod.snd h1)
      · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact q1Vertex_ne_q2Vertex b (k + 1) h2
        · dsimp at h1; omega
      · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

private theorem cellWordVertex_ne_q2 (b : ℕ) :
    (m : ℕ) → (w : Fin m → Fin (b + 2)) → {v : BDVertex b 1} →
      v ≠ q1Vertex b 1 → v ≠ q2Vertex b 1 →
      cellWordVertex b m w v ≠ q2Vertex b (m + 1)
  | 0, _, _, _, hv2 => hv2
  | k + 1, w, v, hv1, hv2 => by
      intro h
      have hrel : GlueRel b (q1Vertex b (k + 1)) (q2Vertex b (k + 1))
          (w 0, cellWordVertex b k (Fin.tail w) v) (⟨b + 1, by omega⟩, q2Vertex b (k + 1)) :=
        Quotient.exact h
      rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
      · exact cellWordVertex_ne_q2 b k (Fin.tail w) hv1 hv2 (congrArg Prod.snd h1)
      · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
      · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp at h1; omega
        · exact q1Vertex_ne_q2Vertex b (k + 1) h2.symm

private theorem cellWordVertex_injective (b : ℕ) :
    (m : ℕ) → ∀ {w₁ w₂ : Fin m → Fin (b + 2)} {v₁ v₂ : BDVertex b 1},
      v₁ ≠ q1Vertex b 1 → v₁ ≠ q2Vertex b 1 →
      v₂ ≠ q1Vertex b 1 → v₂ ≠ q2Vertex b 1 →
      cellWordVertex b m w₁ v₁ = cellWordVertex b m w₂ v₂ → w₁ = w₂ ∧ v₁ = v₂
  | 0, w₁, w₂, v₁, v₂, _, _, _, _, h => ⟨Subsingleton.elim w₁ w₂, h⟩
  | k + 1, w₁, w₂, v₁, v₂, hv1, hv2, hw1, hw2, h => by
      have hrel : GlueRel b (q1Vertex b (k + 1)) (q2Vertex b (k + 1))
          (w₁ 0, cellWordVertex b k (Fin.tail w₁) v₁)
          (w₂ 0, cellWordVertex b k (Fin.tail w₂) v₂) := Quotient.exact h
      rcases hrel with h1 | ⟨hxL, _⟩ | ⟨hxR, _⟩
      · have h0 : w₁ 0 = w₂ 0 := congrArg Prod.fst h1
        have htail := cellWordVertex_injective b k hv1 hv2 hw1 hw2 (congrArg Prod.snd h1)
        refine ⟨funext fun i ↦ ?_, htail.2⟩
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun htail.1 j
      · rcases hxL with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (cellWordVertex_ne_q2 b k (Fin.tail w₁) hv1 hv2 h2)
        · exact False.elim (cellWordVertex_ne_q1 b k (Fin.tail w₁) hv1 hv2 h2)
      · rcases hxR with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (cellWordVertex_ne_q2 b k (Fin.tail w₁) hv1 hv2 h2)
        · exact False.elim (cellWordVertex_ne_q1 b k (Fin.tail w₁) hv1 hv2 h2)

private theorem innerLeftVertex_ne_q1 (b ℓ : ℕ) : innerLeftVertex b ℓ ≠ q1Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b, by omega⟩, q2Vertex b ℓ) (⟨b, by omega⟩, q1Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
  · exact q1Vertex_ne_q2Vertex b ℓ (congrArg Prod.snd h1).symm
  · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact q1Vertex_ne_q2Vertex b ℓ h2
    · dsimp at h1; omega
  · rcases hxR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

private theorem innerLeftVertex_ne_q2 (b ℓ : ℕ) : innerLeftVertex b ℓ ≠ q2Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b, by omega⟩, q2Vertex b ℓ) (⟨b + 1, by omega⟩, q2Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
  · have := congrArg (fun p ↦ p.1.val) h1; dsimp at this; omega
  · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hxR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

private theorem innerRightVertex_ne_q1 (b ℓ : ℕ) : innerRightVertex b ℓ ≠ q1Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b + 1, by omega⟩, q1Vertex b ℓ) (⟨b, by omega⟩, q1Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨hxL, _⟩ | ⟨_, hyR⟩
  · have := congrArg (fun p ↦ p.1.val) h1; dsimp at this; omega
  · rcases hxL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

private theorem innerRightVertex_ne_q2 (b ℓ : ℕ) : innerRightVertex b ℓ ≠ q2Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b + 1, by omega⟩, q1Vertex b ℓ) (⟨b + 1, by omega⟩, q2Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨hxL, _⟩ | ⟨_, hyR⟩
  · exact q1Vertex_ne_q2Vertex b ℓ (congrArg Prod.snd h1)
  · rcases hxL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp at h1; omega
    · exact q1Vertex_ne_q2Vertex b ℓ h2.symm

/-- Level-`m` Green kernel contribution $G_{\mathrm{level}}(m; p, q)$ on $K_b \times K_b$
(`eq:greensfunctionfinite`, Definition `def:greensfunction`). -/
def greenLevelKernel (b m : ℕ) (p q : BubbleDiamondFractal b) : ℝ :=
  (renormConst b) ^ (m + 2) *
    ∑ w : Fin m → Fin (b + 2),
      let x1 := cellWordVertex b m w (innerLeftVertex b 0)
      let x2 := cellWordVertex b m w (innerRightVertex b 0)
      (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
        tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
        tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
        (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q

theorem greenLevelKernel_def (b m : ℕ) (p q : BubbleDiamondFractal b) :
    greenLevelKernel b m p q =
      (renormConst b) ^ (m + 2) *
        ∑ w : Fin m → Fin (b + 2),
          let x1 := cellWordVertex b m w (innerLeftVertex b 0)
          let x2 := cellWordVertex b m w (innerRightVertex b 0)
          (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
            tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
            tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
            (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q :=
  rfl

/-- Continuous Green's function $G(p, q)$ on $K_b \times K_b$ (Definition `def:greensfunction`). -/
def greenFunction (b : ℕ) (p q : BubbleDiamondFractal b) : ℝ :=
  ∑' m : ℕ, greenLevelKernel b m p q

theorem greenFunction_def (b : ℕ) (p q : BubbleDiamondFractal b) :
    greenFunction b p q = ∑' m : ℕ, greenLevelKernel b m p q := rfl

theorem greenLevelKernel_nonneg {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (p q : BubbleDiamondFractal b) :
    0 ≤ greenLevelKernel b m p q := by
  unfold greenLevelKernel
  refine mul_nonneg (pow_nonneg (renormConst_pos hb).le _) (Finset.sum_nonneg fun w _ ↦ ?_)
  have h1 := tentFunction_nonneg hb (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p
  have h2 := tentFunction_nonneg hb (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) q
  have h3 := tentFunction_nonneg hb (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p
  have h4 := tentFunction_nonneg hb (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) q
  have hc : 0 ≤ ((b : ℝ) + 1) / (b : ℝ) := by positivity
  positivity

theorem greenLevelKernel_symm (b m : ℕ) (p q : BubbleDiamondFractal b) :
    greenLevelKernel b m p q = greenLevelKernel b m q p := by
  unfold greenLevelKernel
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  ring

theorem greenLevelKernel_q1_left {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (q : BubbleDiamondFractal b) :
    greenLevelKernel b m (q1Fractal b) q = 0 := by
  unfold greenLevelKernel
  refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun w _ ↦ ?_))
  have hx1 := cellWordVertex_ne_q1 b m w (innerLeftVertex_ne_q1 b 0) (innerLeftVertex_ne_q2 b 0)
  have hx2 := cellWordVertex_ne_q1 b m w (innerRightVertex_ne_q1 b 0) (innerRightVertex_ne_q2 b 0)
  simp [tentFunction_q1Fractal_eq_zero hb (m + 1) hx1,
    tentFunction_q1Fractal_eq_zero hb (m + 1) hx2]

theorem greenLevelKernel_q2_left {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (q : BubbleDiamondFractal b) :
    greenLevelKernel b m (q2Fractal b) q = 0 := by
  unfold greenLevelKernel
  refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun w _ ↦ ?_))
  have hx1 := cellWordVertex_ne_q2 b m w (innerLeftVertex_ne_q1 b 0) (innerLeftVertex_ne_q2 b 0)
  have hx2 := cellWordVertex_ne_q2 b m w (innerRightVertex_ne_q1 b 0) (innerRightVertex_ne_q2 b 0)
  simp [tentFunction_q2Fractal_eq_zero hb (m + 1) hx1,
    tentFunction_q2Fractal_eq_zero hb (m + 1) hx2]

theorem greenLevelKernel_le {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (p q : BubbleDiamondFractal b) :
    greenLevelKernel b m p q ≤ 3 * (renormConst b) ^ (m + 2) := by
  unfold greenLevelKernel
  have hr : 0 ≤ (renormConst b) ^ (m + 2) := pow_nonneg (renormConst_pos hb).le _
  have hc : ((b : ℝ) + 1) / (b : ℝ) ≤ 2 := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum_pair : ∑ w : Fin m → Fin (b + 2),
      (tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p +
       tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p) ≤ 1 := by
    let emb : (Fin m → Fin (b + 2)) × Fin 2 ↪ BDVertex b (m + 1) :=
      ⟨fun a ↦ if a.2 = 0 then cellWordVertex b m a.1 (innerLeftVertex b 0)
        else cellWordVertex b m a.1 (innerRightVertex b 0), by
        rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ h
        fin_cases j₁ <;> fin_cases j₂
        · dsimp only at h
          have hw := (cellWordVertex_injective b m (innerLeftVertex_ne_q1 b 0)
            (innerLeftVertex_ne_q2 b 0) (innerLeftVertex_ne_q1 b 0)
            (innerLeftVertex_ne_q2 b 0) h).1
          exact Prod.ext hw rfl
        · dsimp only at h
          have hv := (cellWordVertex_injective b m (innerLeftVertex_ne_q1 b 0)
            (innerLeftVertex_ne_q2 b 0) (innerRightVertex_ne_q1 b 0)
            (innerRightVertex_ne_q2 b 0) h).2
          exact False.elim (innerLeftVertex_ne_innerRightVertex b 0 hv)
        · dsimp only at h
          have hv := (cellWordVertex_injective b m (innerRightVertex_ne_q1 b 0)
            (innerRightVertex_ne_q2 b 0) (innerLeftVertex_ne_q1 b 0)
            (innerLeftVertex_ne_q2 b 0) h).2
          exact False.elim (innerLeftVertex_ne_innerRightVertex b 0 hv.symm)
        · dsimp only at h
          have hw := (cellWordVertex_injective b m (innerRightVertex_ne_q1 b 0)
            (innerRightVertex_ne_q2 b 0) (innerRightVertex_ne_q1 b 0)
            (innerRightVertex_ne_q2 b 0) h).1
          exact Prod.ext hw rfl⟩
    have hsplit : ∑ w : Fin m → Fin (b + 2),
        (tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p +
         tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p) =
        ∑ a ∈ Finset.univ.image emb, tentFunction b (m + 1) a p := by
      rw [Finset.sum_image (fun a _ c _ h ↦ emb.injective h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fin.sum_univ_two]
      rfl
    rw [hsplit, ← sum_tentFunction_eq_one hb (m + 1) p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ ↦ tentFunction_nonneg hb (m + 1) z p
  have hterm : ∑ w : Fin m → Fin (b + 2),
      (let x1 := cellWordVertex b m w (innerLeftVertex b 0)
       let x2 := cellWordVertex b m w (innerRightVertex b 0)
       (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x1 q +
         tentFunction b (m + 1) x1 p * tentFunction b (m + 1) x2 q +
         tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x1 q +
         (((b : ℝ) + 1) / (b : ℝ)) * tentFunction b (m + 1) x2 p * tentFunction b (m + 1) x2 q) ≤
      3 := by
    calc
      _ ≤ ∑ w : Fin m → Fin (b + 2),
            3 * (tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p +
                 tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          dsimp only
          set u1 := tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p
          set v1 := tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) q
          set u2 := tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p
          set v2 := tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) q
          have h1 : 0 ≤ u1 := tentFunction_nonneg hb (m + 1) _ p
          have h2 : 0 ≤ v1 := tentFunction_nonneg hb (m + 1) _ q
          have h3 : 0 ≤ u2 := tentFunction_nonneg hb (m + 1) _ p
          have h4 : 0 ≤ v2 := tentFunction_nonneg hb (m + 1) _ q
          have h2le : v1 ≤ 1 := tentFunction_le_one hb (m + 1) _ q
          have h4le : v2 ≤ 1 := tentFunction_le_one hb (m + 1) _ q
          have ha1 : ((b : ℝ) + 1) / (b : ℝ) * u1 * v1 ≤ 2 * u1 * v1 := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg h1 h2)
          have ha2 : ((b : ℝ) + 1) / (b : ℝ) * u2 * v2 ≤ 2 * u2 * v2 := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg h3 h4)
          have hb11 : u1 * v1 ≤ u1 := by simpa using mul_le_mul_of_nonneg_left h2le h1
          have hb12 : u1 * v2 ≤ u1 := by simpa using mul_le_mul_of_nonneg_left h4le h1
          have hb21 : u2 * v1 ≤ u2 := by simpa using mul_le_mul_of_nonneg_left h2le h3
          have hb22 : u2 * v2 ≤ u2 := by simpa using mul_le_mul_of_nonneg_left h4le h3
          calc
            ((b : ℝ) + 1) / (b : ℝ) * u1 * v1 + u1 * v2 + u2 * v1 +
                ((b : ℝ) + 1) / (b : ℝ) * u2 * v2 ≤
              2 * u1 * v1 + u1 * v2 + u2 * v1 + 2 * u2 * v2 := by linarith
            _ = 2 * (u1 * v1) + u1 * v2 + u2 * v1 + 2 * (u2 * v2) := by ring
            _ ≤ 2 * u1 + u1 + u2 + 2 * u2 := by linarith
            _ = 3 * (u1 + u2) := by ring
      _ = 3 * ∑ w : Fin m → Fin (b + 2),
            (tentFunction b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)) p +
             tentFunction b (m + 1) (cellWordVertex b m w (innerRightVertex b 0)) p) := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * 1 := by linarith
      _ = 3 := mul_one 3
  calc
    (renormConst b) ^ (m + 2) * _ ≤ (renormConst b) ^ (m + 2) * 3 :=
      mul_le_mul_of_nonneg_left hterm hr
    _ = 3 * (renormConst b) ^ (m + 2) := mul_comm _ _

theorem continuous_greenLevelKernel (b m : ℕ) :
    Continuous (fun pq : BubbleDiamondFractal b × BubbleDiamondFractal b ↦
      greenLevelKernel b m pq.1 pq.2) := by
  unfold greenLevelKernel
  refine continuous_const.mul (continuous_finset_sum' _ _ fun w _ ↦ ?_)
  dsimp only
  have hfst : Continuous (fun pq : BubbleDiamondFractal b × BubbleDiamondFractal b ↦ pq.1) :=
    continuous_fst
  have hsnd : Continuous (fun pq : BubbleDiamondFractal b × BubbleDiamondFractal b ↦ pq.2) :=
    continuous_snd
  have hc1 := (tentFunction_continuous b (m + 1)
    (cellWordVertex b m w (innerLeftVertex b 0))).comp hfst
  have hc2 := (tentFunction_continuous b (m + 1)
    (cellWordVertex b m w (innerLeftVertex b 0))).comp hsnd
  have hc3 := (tentFunction_continuous b (m + 1)
    (cellWordVertex b m w (innerRightVertex b 0))).comp hfst
  have hc4 := (tentFunction_continuous b (m + 1)
    (cellWordVertex b m w (innerRightVertex b 0))).comp hsnd
  fun_prop

theorem summable_greenLevelKernel_bound {b : ℕ} (hb : 1 ≤ b) :
    Summable (fun m : ℕ ↦ 3 * (renormConst b) ^ (m + 2)) := by
  have hrew : (fun m : ℕ ↦ 3 * (renormConst b) ^ (m + 2)) =
      fun m : ℕ ↦ (3 * (renormConst b) ^ 2) * (renormConst b) ^ m := by
    ext m; rw [pow_add]; ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (renormConst_pos hb).le (renormConst_lt_half b |>.trans
    (by norm_num))).mul_left _

theorem summable_greenLevelKernel {b : ℕ} (hb : 1 ≤ b) (p q : BubbleDiamondFractal b) :
    Summable (fun m : ℕ ↦ greenLevelKernel b m p q) :=
  Summable.of_nonneg_of_le (fun m ↦ greenLevelKernel_nonneg hb m p q)
    (fun m ↦ greenLevelKernel_le hb m p q) (summable_greenLevelKernel_bound hb)

/-- Joint continuity of Green's function $G(p, q)$ on $K_b \times K_b$
(Definition `def:greensfunction`). -/
theorem continuous_greenFunction {b : ℕ} (hb : 1 ≤ b) :
    Continuous (fun pq : BubbleDiamondFractal b × BubbleDiamondFractal b ↦
      greenFunction b pq.1 pq.2) := by
  refine continuous_tsum (fun m ↦ continuous_greenLevelKernel b m)
    (summable_greenLevelKernel_bound hb) fun m pq ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (greenLevelKernel_nonneg hb m pq.1 pq.2)]
  exact greenLevelKernel_le hb m pq.1 pq.2

theorem greenFunction_nonneg {b : ℕ} (hb : 1 ≤ b) (p q : BubbleDiamondFractal b) :
    0 ≤ greenFunction b p q :=
  tsum_nonneg fun m ↦ greenLevelKernel_nonneg hb m p q

theorem greenFunction_symm (b : ℕ) (p q : BubbleDiamondFractal b) :
    greenFunction b p q = greenFunction b q p := by
  unfold greenFunction
  congr 1
  ext m
  exact greenLevelKernel_symm b m p q

theorem greenFunction_q1_left {b : ℕ} (hb : 1 ≤ b) (q : BubbleDiamondFractal b) :
    greenFunction b (q1Fractal b) q = 0 := by
  unfold greenFunction
  simp [greenLevelKernel_q1_left hb]

theorem greenFunction_q2_left {b : ℕ} (hb : 1 ≤ b) (q : BubbleDiamondFractal b) :
    greenFunction b (q2Fractal b) q = 0 := by
  unfold greenFunction
  simp [greenLevelKernel_q2_left hb]

theorem greenFunction_q1_right {b : ℕ} (hb : 1 ≤ b) (p : BubbleDiamondFractal b) :
    greenFunction b p (q1Fractal b) = 0 := by
  rw [greenFunction_symm, greenFunction_q1_left hb]

theorem greenFunction_q2_right {b : ℕ} (hb : 1 ≤ b) (p : BubbleDiamondFractal b) :
    greenFunction b p (q2Fractal b) = 0 := by
  rw [greenFunction_symm, greenFunction_q2_left hb]

/-! ### Green Integral Operator, $L^2(\mu)$ Symmetry, and Hilbert-Schmidt Bound -/

/-- Green integral operator $(G_{\mathrm{op}} f)(p) = -\int_{K_b} G(p, q) f(q)\,d\mu(q)$
(`Proposition 2.11`). -/
def greenOperator (b : ℕ) (f : BubbleDiamondFractal b → ℝ) (p : BubbleDiamondFractal b) : ℝ :=
  -∫ q, greenFunction b p q * f q ∂(selfSimilarMeasure b)

theorem greenOperator_def (b : ℕ) (f : BubbleDiamondFractal b → ℝ) (p : BubbleDiamondFractal b) :
    greenOperator b f p = -∫ q, greenFunction b p q * f q ∂(selfSimilarMeasure b) := rfl

/-- Squared $L^2(\mu \otimes \mu)$ Hilbert-Schmidt norm $\|G\|_2^2$ of Green's function. -/
def greenL2NormSq (b : ℕ) : ℝ :=
  ∫ p, ∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b) ∂(selfSimilarMeasure b)

/-- $L^2(\mu \otimes \mu)$ norm $\|G\|_2$ of Green's function (`Corollary 4.9`). -/
def greenL2Norm (b : ℕ) : ℝ :=
  Real.sqrt (greenL2NormSq b)

theorem greenL2NormSq_nonneg (b : ℕ) : 0 ≤ greenL2NormSq b := by
  unfold greenL2NormSq
  exact integral_nonneg fun p ↦ integral_nonneg fun q ↦ sq_nonneg _

theorem greenL2Norm_nonneg (b : ℕ) : 0 ≤ greenL2Norm b :=
  Real.sqrt_nonneg _

theorem greenOperator_q1 {b : ℕ} (hb : 1 ≤ b) (f : BubbleDiamondFractal b → ℝ) :
    greenOperator b f (q1Fractal b) = 0 := by
  unfold greenOperator
  simp [greenFunction_q1_left hb]

theorem greenOperator_q2 {b : ℕ} (hb : 1 ≤ b) (f : BubbleDiamondFractal b → ℝ) :
    greenOperator b f (q2Fractal b) = 0 := by
  unfold greenOperator
  simp [greenFunction_q2_left hb]

theorem continuous_greenOperator {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    Continuous (greenOperator b f) :=
  (continuous_integral_of_continuous hb
    ((continuous_greenFunction hb).mul (hf.comp continuous_snd))).neg

/-- Self-adjointness of `greenOperator` in $L^2(\mu)$:
$\int_{K_b} (G_{\mathrm{op}} f) g\,d\mu = \int_{K_b} f (G_{\mathrm{op}} g)\,d\mu$. -/
theorem greenOperator_symm {b : ℕ} (hb : 1 ≤ b)
    {f g : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ p, greenOperator b f p * g p ∂(selfSimilarMeasure b) =
      ∫ p, f p * greenOperator b g p ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  unfold greenOperator
  have h1 : ∀ p, (-∫ q, greenFunction b p q * f q ∂(selfSimilarMeasure b)) * g p =
      -(∫ q, greenFunction b p q * f q * g p ∂(selfSimilarMeasure b)) := by
    intro p
    rw [neg_mul, ← integral_mul_const]
  have h2 : ∀ q, f q * (-∫ p, greenFunction b q p * g p ∂(selfSimilarMeasure b)) =
      -(∫ p, greenFunction b p q * f q * g p ∂(selfSimilarMeasure b)) := by
    intro q
    rw [mul_neg, ← integral_const_mul]
    congr 2
    ext p
    rw [greenFunction_symm]
    ring
  simp_rw [h1, h2, integral_neg]
  congr 1
  have hint : Integrable (Function.uncurry fun p q ↦ greenFunction b p q * f q * g p)
      ((selfSimilarMeasure b).prod (selfSimilarMeasure b)) := by
    have hcont : Continuous (fun pq : BubbleDiamondFractal b × BubbleDiamondFractal b ↦
        greenFunction b pq.1 pq.2 * f pq.2 * g pq.1) :=
      ((continuous_greenFunction hb).mul (hf.comp continuous_snd)).mul (hg.comp continuous_fst)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_integral_swap hint

/-- Hilbert-Schmidt $L^2(\mu)$ bound for `greenOperator`:
$\int_{K_b} (G_{\mathrm{op}} f)^2\,d\mu \le \|G\|_2^2 \int_{K_b} f^2\,d\mu$. -/
theorem greenOperator_l2_bound {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    ∫ p, (greenOperator b f p) ^ 2 ∂(selfSimilarMeasure b) ≤
      greenL2NormSq b * ∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hcs : ∀ p : BubbleDiamondFractal b,
      (greenOperator b f p) ^ 2 ≤
        (∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b)) *
          (∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b)) := by
    intro p
    unfold greenOperator
    rw [neg_sq]
    have hGp : Continuous (fun q ↦ greenFunction b p q) :=
      (continuous_greenFunction hb).comp (continuous_const.prodMk continuous_id)
    have hA2 : Integrable (fun q ↦ (greenFunction b p q) ^ 2) (selfSimilarMeasure b) :=
      (hGp.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hB2 : Integrable (fun q ↦ (f q) ^ 2) (selfSimilarMeasure b) :=
      (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hAB : Integrable (fun q ↦ greenFunction b p q * f q) (selfSimilarMeasure b) :=
      (hGp.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hquad : ∀ t : ℝ,
        0 ≤ (∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b)) * t ^ 2 -
          2 * (∫ q, greenFunction b p q * f q ∂(selfSimilarMeasure b)) * t +
          (∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b)) := by
      intro t
      have h0 : 0 ≤ ∫ q, (t * greenFunction b p q - f q) ^ 2 ∂(selfSimilarMeasure b) :=
        integral_nonneg fun q ↦ sq_nonneg _
      have hexp : (fun q ↦ (t * greenFunction b p q - f q) ^ 2) = fun q ↦
          (t ^ 2 * (greenFunction b p q) ^ 2 -
            2 * t * (greenFunction b p q * f q)) + (f q) ^ 2 := by
        ext q; ring
      rw [hexp] at h0
      refine le_trans h0 (le_of_eq ?_)
      refine (integral_add ((hA2.const_mul _).sub (hAB.const_mul _)) hB2).trans ?_
      dsimp only [Pi.sub_apply]
      rw [integral_sub (hA2.const_mul _) (hAB.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    set A := ∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b)
    set B := ∫ q, greenFunction b p q * f q ∂(selfSimilarMeasure b)
    set C := ∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b)
    have hA0 : 0 ≤ A := integral_nonneg fun q ↦ sq_nonneg _
    have hC0 : 0 ≤ C := integral_nonneg fun q ↦ sq_nonneg _
    by_cases hA : A = 0
    · by_cases hB : B = 0
      · simp [hA, hB]
      · have ht := hquad ((C + 1) / (2 * B))
        rw [hA] at ht
        have hcalc : 0 * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
          field_simp [hB]
          ring
        linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hmin := hquad (B / A)
      have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']
        ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ A * C - B ^ 2 :=
        (div_nonneg_iff.mp hmin).resolve_right (fun h ↦ by linarith) |>.1
      linarith
  calc
    ∫ p, (greenOperator b f p) ^ 2 ∂(selfSimilarMeasure b) ≤
        ∫ p, (∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b)) *
          (∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b)) ∂(selfSimilarMeasure b) := by
      refine integral_mono ?_ ?_ hcs
      · exact ((continuous_greenOperator hb hf).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · have hcont_int :
            Continuous (fun p ↦ ∫ q, (greenFunction b p q) ^ 2 ∂(selfSimilarMeasure b)) :=
          continuous_integral_of_continuous hb ((continuous_greenFunction hb).pow 2)
        exact (hcont_int.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    _ = greenL2NormSq b * ∫ q, (f q) ^ 2 ∂(selfSimilarMeasure b) := by
      rw [integral_mul_const]
      rfl

/-! ### Uniqueness of the Dirichlet Problem (`Proposition 2.11`) -/

/-- Uniqueness for the Dirichlet problem on $K_b$ (Proposition 2.11): if $\Delta u = \Delta v$
and $u, v$ agree at $q_1$ and $q_2$, then $u = v$ everywhere on $K_b$. -/
theorem dirichlet_unique {b : ℕ} (hb : 1 ≤ b)
    {u v f : BubbleDiamondFractal b → ℝ}
    (hu : HasWeakLaplacian b u f) (hv : HasWeakLaplacian b v f)
    (hq1 : u (q1Fractal b) = v (q1Fractal b)) (hq2 : u (q2Fractal b) = v (q2Fractal b)) :
    u = v := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  let w : BubbleDiamondFractal b → ℝ := u - v
  have hw_dom : InEnergyDom b w := inEnergyDom_sub hb hu.1 hv.1
  have hw_q1 : w (q1Fractal b) = 0 := sub_eq_zero.mpr hq1
  have hw_q2 : w (q2Fractal b) = 0 := sub_eq_zero.mpr hq2
  have h1 := hu.2.2 w hw_dom hw_q1 hw_q2
  have h2 := hv.2.2 w hw_dom hw_q1 hw_q2
  have hE0 : energyForm b (restrictStar w) (restrictStar w) = 0 := by
    have hsplit : energyForm b (restrictStar w) (restrictStar w) =
        energyForm b (restrictStar w) (restrictStar u - restrictStar v) := rfl
    rw [hsplit, energyForm_sub_right hb hw_dom.2 hu.1.2 hv.1.2,
      energyForm_symm b (restrictStar w) (restrictStar u),
      energyForm_symm b (restrictStar w) (restrictStar v), h1, h2, sub_self]
  have hge0 : graphEnergy b (restrictStar w) = 0 := by
    have hpol : energyForm b (restrictStar w) (restrictStar w) =
        graphEnergy b (restrictStar w) := by
      rw [energyForm_def]
      have hadd : restrictStar w + restrictStar w = (2 : ℝ) • restrictStar w := by
        ext q; simp [two_mul]
      have hsub : restrictStar w - restrictStar w = 0 := sub_self _
      have h0 : graphEnergy b 0 = 0 := by
        rw [graphEnergy_def]
        simp only [energySeq_def, graphEnergyLevel_def]
        simp
      rw [hadd, hsub, h0, sub_zero]
      have h2 : graphEnergy b ((2 : ℝ) • restrictStar w) = 4 * graphEnergy b (restrictStar w) := by
        have htL := tendsto_atTop_ciSup (energySeq_monotone hb ((2 : ℝ) • restrictStar w))
          (hasFiniteEnergy_smul 2 hw_dom.2)
        have htR := (tendsto_const_nhds (x := (4 : ℝ))).mul
          (tendsto_atTop_ciSup (energySeq_monotone hb (restrictStar w)) hw_dom.2)
        have hseq : ∀ m : ℕ,
            energySeq b ((2 : ℝ) • restrictStar w) m = 4 * energySeq b (restrictStar w) m := by
          intro m
          rw [energySeq_def, energySeq_def, graphEnergyLevel_def, graphEnergyLevel_def]
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          ring
        exact tendsto_nhds_unique (htL.congr hseq) htR
      rw [h2]; ring
    linarith
  have hstar0 : ∀ q : BDVertexStar b, restrictStar w q = 0 := by
    intro q
    refine Quotient.inductionOn q fun ⟨ℓ, z⟩ ↦ ?_
    have hEℓ0 : graphEnergyLevel b ℓ (restrictStar w ∘ toVertexStar b ℓ) = 0 := by
      have hle := energySeq_le_graphEnergy hw_dom.2 ℓ
      rw [energySeq_def] at hle
      have hnonneg := graphEnergyLevel_nonneg hb ℓ (restrictStar w ∘ toVertexStar b ℓ)
      linarith
    have hdiff := vertex_abs_sub_le_energy hb ℓ (restrictStar w ∘ toVertexStar b ℓ) z (q1Vertex b ℓ)
    rw [hEℓ0, Real.sqrt_zero, mul_zero] at hdiff
    have hq1_val : (restrictStar w ∘ toVertexStar b ℓ) (q1Vertex b ℓ) = 0 := by
      rw [Function.comp_apply, restrictStar_def, toVertexStar_q1Vertex]
      exact hw_q1
    rw [hq1_val, sub_zero] at hdiff
    exact abs_nonpos_iff.mp hdiff
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  ext p
  have hw0 : w p = 0 :=
    congrFun (hdense.equalizer hw_dom.1 continuous_const (funext hstar0)) p
  exact sub_eq_zero.mp hw0

end Papers.arxiv_2411_16881
