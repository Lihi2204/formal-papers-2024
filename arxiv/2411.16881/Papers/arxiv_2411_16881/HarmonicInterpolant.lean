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

public import Papers.arxiv_2411_16881.DirichletSolver

/-!
# Piecewise Harmonic Interpolants and Interior Tent Pairings on $K_b$

This module develops the finite-level piecewise harmonic approximation machinery used to prove
existence for the Dirichlet problem on $K_b$:

- **Piecewise harmonic interpolant** (`harmonicInterpolant`, `harmonicInterpolant_inEnergyDom`,
  `harmonicInterpolant_eq_sum_tent`, `harmonicInterpolant_diff_eq_sum_interior`):
  $g_m = H_m(g|_{V_m}) = \sum_{z \in V_m} g(z)\psi_z^{(m)}$, with increment
  $g_{m+1} - g_m$ supported on the level-$(m+1)$ interior vertices.
- **Uniform convergence of $g_m \to g$** (`tendsto_harmonicInterpolant_integral`):
  $\int_{K_b} f g_M\,d\mu \to \int_{K_b} f g\,d\mu$ for all $f, g \in C(K_b)$.
- **Interior tent energy pairings** (`energyForm_tentFunction_inner`,
  `harmonicInterpolant_cellWordVertex`): explicit cell-level evaluation of
  $\mathcal{E}(\psi_{x_1(w)}^{(m+1)}, \varphi)$ and $\mathcal{E}(\psi_{x_2(w)}^{(m+1)}, \varphi)$.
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

/-! ### Separation Lemmas for Cell Interior Vertices -/

theorem cellWordVertex_ne_q1_of_interior (b : ℕ) :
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
      · exact cellWordVertex_ne_q1_of_interior b k (Fin.tail w) hv1 hv2 (congrArg Prod.snd h1)
      · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact q1Vertex_ne_q2Vertex b (k + 1) h2
        · dsimp at h1; omega
      · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

theorem cellWordVertex_ne_q2_of_interior (b : ℕ) :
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
      · exact cellWordVertex_ne_q2_of_interior b k (Fin.tail w) hv1 hv2 (congrArg Prod.snd h1)
      · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
      · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp at h1; omega
        · exact q1Vertex_ne_q2Vertex b (k + 1) h2.symm

theorem cellWordVertex_ne_of_ne (b : ℕ) :
    (m : ℕ) → (w₁ w₂ : Fin m → Fin (b + 2)) → {v₁ v₂ : BDVertex b 1} →
      v₁ ≠ v₂ → v₂ ≠ q1Vertex b 1 → v₂ ≠ q2Vertex b 1 →
      cellWordVertex b m w₁ v₁ ≠ cellWordVertex b m w₂ v₂
  | 0, _, _, _, _, hne, _, _ => hne
  | k + 1, w₁, w₂, v₁, v₂, hne, hv21, hv22 => by
      intro h
      have hrel : GlueRel b (q1Vertex b (k + 1)) (q2Vertex b (k + 1))
          (w₁ 0, cellWordVertex b k (Fin.tail w₁) v₁)
          (w₂ 0, cellWordVertex b k (Fin.tail w₂) v₂) := Quotient.exact h
      rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
      · exact cellWordVertex_ne_of_ne b k (Fin.tail w₁) (Fin.tail w₂) hne hv21 hv22
          (congrArg Prod.snd h1)
      · rcases hyL with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact cellWordVertex_ne_q2_of_interior b k (Fin.tail w₂) hv21 hv22 h2
        · exact cellWordVertex_ne_q1_of_interior b k (Fin.tail w₂) hv21 hv22 h2
      · rcases hyR with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact cellWordVertex_ne_q2_of_interior b k (Fin.tail w₂) hv21 hv22 h2
        · exact cellWordVertex_ne_q1_of_interior b k (Fin.tail w₂) hv21 hv22 h2

theorem cellWordVertex_injective' (b : ℕ) :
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
        have htail := cellWordVertex_injective' b k hv1 hv2 hw1 hw2 (congrArg Prod.snd h1)
        refine ⟨funext fun i ↦ ?_, htail.2⟩
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun htail.1 j
      · rcases hxL with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (cellWordVertex_ne_q2_of_interior b k (Fin.tail w₁) hv1 hv2 h2)
        · exact False.elim (cellWordVertex_ne_q1_of_interior b k (Fin.tail w₁) hv1 hv2 h2)
      · rcases hxR with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact False.elim (cellWordVertex_ne_q2_of_interior b k (Fin.tail w₁) hv1 hv2 h2)
        · exact False.elim (cellWordVertex_ne_q1_of_interior b k (Fin.tail w₁) hv1 hv2 h2)

theorem innerLeftVertex_ne_q1_succ (b ℓ : ℕ) : innerLeftVertex b ℓ ≠ q1Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b, by omega⟩, q2Vertex b ℓ) (⟨b, by omega⟩, q1Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
  · exact q1Vertex_ne_q2Vertex b ℓ (congrArg Prod.snd h1).symm
  · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact q1Vertex_ne_q2Vertex b ℓ h2
    · dsimp at h1; omega
  · rcases hxR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

theorem innerLeftVertex_ne_q2_succ (b ℓ : ℕ) : innerLeftVertex b ℓ ≠ q2Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b, by omega⟩, q2Vertex b ℓ) (⟨b + 1, by omega⟩, q2Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨_, hyL⟩ | ⟨hxR, _⟩
  · have := congrArg (fun p ↦ p.1.val) h1; dsimp at this; omega
  · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hxR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

theorem innerRightVertex_ne_q1_succ (b ℓ : ℕ) : innerRightVertex b ℓ ≠ q1Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b + 1, by omega⟩, q1Vertex b ℓ) (⟨b, by omega⟩, q1Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨hxL, _⟩ | ⟨_, hyR⟩
  · have := congrArg (fun p ↦ p.1.val) h1; dsimp at this; omega
  · rcases hxL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega

theorem innerRightVertex_ne_q2_succ (b ℓ : ℕ) : innerRightVertex b ℓ ≠ q2Vertex b (ℓ + 1) := by
  intro h
  have hrel : GlueRel b (q1Vertex b ℓ) (q2Vertex b ℓ)
      (⟨b + 1, by omega⟩, q1Vertex b ℓ) (⟨b + 1, by omega⟩, q2Vertex b ℓ) := Quotient.exact h
  rcases hrel with h1 | ⟨hxL, _⟩ | ⟨_, hyR⟩
  · exact q1Vertex_ne_q2Vertex b ℓ (congrArg Prod.snd h1)
  · rcases hxL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
  · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
    · dsimp at h1; omega
    · exact q1Vertex_ne_q2Vertex b ℓ h2.symm

/-! ### Piecewise Harmonic Interpolant $g_m = H_m(g|_{V_m})$ -/

/-- Level-$m$ piecewise harmonic interpolant $g_m = H_m(g|_{V_m}) \in C(K_b)$. -/
def harmonicInterpolant (b m : ℕ) (g : BubbleDiamondFractal b → ℝ) :
    BubbleDiamondFractal b → ℝ :=
  extendFractal b (harmonicExtStar b m (restrictStar g ∘ toVertexStar b m))

theorem harmonicInterpolant_def (b m : ℕ) (g : BubbleDiamondFractal b → ℝ) :
    harmonicInterpolant b m g =
      extendFractal b (harmonicExtStar b m (restrictStar g ∘ toVertexStar b m)) := rfl

theorem harmonicInterpolant_inEnergyDom {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (g : BubbleDiamondFractal b → ℝ) :
    InEnergyDom b (harmonicInterpolant b m g) := by
  unfold harmonicInterpolant
  refine ⟨continuous_extendFractal b _, ?_⟩
  have hcoe : restrictStar (extendFractal b
      (harmonicExtStar b m (restrictStar g ∘ toVertexStar b m))) =
      harmonicExtStar b m (restrictStar g ∘ toVertexStar b m) := by
    ext q
    exact extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1 q
  rw [hcoe]
  exact (graphEnergy_harmonicExtStar hb m _).1

theorem harmonicInterpolant_toVertexStar {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (g : BubbleDiamondFractal b → ℝ) (v : BDVertex b m) :
    harmonicInterpolant b m g (toVertexStar b m v : BubbleDiamondFractal b) =
      g (toVertexStar b m v : BubbleDiamondFractal b) := by
  unfold harmonicInterpolant
  rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1,
    harmonicExtStar_toVertexStar]
  rfl

theorem harmonicInterpolant_zero_eq_zero {b : ℕ} (hb : 1 ≤ b)
    {g : BubbleDiamondFractal b → ℝ} (hq1 : g (q1Fractal b) = 0) (hq2 : g (q2Fractal b) = 0) :
    harmonicInterpolant b 0 g = 0 := by
  have h0 : (restrictStar g ∘ toVertexStar b 0) = 0 := by
    ext v
    change Fin 2 at v
    fin_cases v
    · change g (toVertexStar b 0 (q1Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q1Vertex]
      exact hq1
    · change g (toVertexStar b 0 (q2Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q2Vertex]
      exact hq2
  ext p
  unfold harmonicInterpolant
  rw [h0]
  have hle0 : ∀ (ℓ : ℕ) (h0 : 0 ≤ ℓ) (w : BDVertex b ℓ),
      harmonicExtLe b 0 ℓ h0 (0 : BDVertex b 0 → ℝ) w = 0 := by
    intro ℓ
    induction ℓ with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro h0 w
        rw [harmonicExtLe_succ_right b 0 k (Nat.zero_le k) h0]
        have hfun : harmonicExtLe b 0 k (Nat.zero_le k) (0 : BDVertex b 0 → ℝ) = fun _ ↦ 0 :=
          funext (ih (Nat.zero_le k))
        rw [hfun]
        exact cellHarmonicExt_const b k 0 w
  have hstar0 : harmonicExtStar b 0 (0 : BDVertex b 0 → ℝ) = 0 := by
    ext q
    refine Quotient.inductionOn q fun ⟨ℓ, w⟩ ↦ ?_
    change harmonicExtStar b 0 (0 : BDVertex b 0 → ℝ) (toVertexStar b ℓ w) = 0
    have hcomp := congrFun (harmonicExtStar_toVertexStar_ge b 0 ℓ (Nat.zero_le ℓ) 0) w
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp]
    exact hle0 ℓ (Nat.zero_le ℓ) w
  rw [hstar0]
  have h0fe : HasFiniteEnergy b (0 : BDVertexStar b → ℝ) := by
    have h := hasFiniteEnergy_sub hb (graphEnergy_harmonicExtStar hb 0 0).1
      (graphEnergy_harmonicExtStar hb 0 0).1
    simpa only [sub_self] using h
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  exact congrFun (hdense.equalizer (continuous_extendFractal b 0) continuous_const
    (funext fun q ↦ extendFractal_coe hb h0fe q)) p

private theorem harmonicExtLe_linear_comb {ι : Type*} (b m : ℕ) :
    (k : ℕ) → (hk : m ≤ k) → (s : Finset ι) → (c : ι → ℝ) → (f : ι → BDVertex b m → ℝ) →
      (u : BDVertex b k) →
      ∑ i ∈ s, c i * harmonicExtLe b m k hk (f i) u =
        harmonicExtLe b m k hk (fun y ↦ ∑ i ∈ s, c i * f i y) u
  | 0, hk, s, c, f, u => by
      obtain rfl : m = 0 := Nat.le_zero.mp hk
      rfl
  | k + 1, hk, s, c, f, u => by
      by_cases hk' : m ≤ k
      · simp_rw [harmonicExtLe_succ_right b m k hk' hk]
        have hfun : (fun z ↦ ∑ i ∈ s, c i * harmonicExtLe b m k hk' (f i) z) =
            harmonicExtLe b m k hk' (fun y ↦ ∑ i ∈ s, c i * f i y) :=
          funext fun z ↦ harmonicExtLe_linear_comb b m k hk' s c f z
        have hsum_cell : ∑ i ∈ s, c i * cellHarmonicExt b k (harmonicExtLe b m k hk' (f i)) u =
            cellHarmonicExt b k (fun z ↦ ∑ i ∈ s, c i * harmonicExtLe b m k hk' (f i) z) u := by
          clear hfun
          classical
          induction s using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              exact (cellHarmonicExt_const b k 0 u).symm
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              rw [ih]
              have h1 := cellHarmonicExt_add b k
                (fun z ↦ c a * harmonicExtLe b m k hk' (f a) z)
                (fun z ↦ ∑ i ∈ s, c i * harmonicExtLe b m k hk' (f i) z) u
              have h2 := cellHarmonicExt_smul b k (c a) (harmonicExtLe b m k hk' (f a)) u
              exact (h1.trans (congrArg (· + _) h2)).symm
        rw [hsum_cell, hfun]
      · obtain rfl : m = k + 1 := by omega
        simp

theorem harmonicInterpolant_eq_sum_tent {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (g : BubbleDiamondFractal b → ℝ) (p : BubbleDiamondFractal b) :
    harmonicInterpolant b m g p =
      ∑ z : BDVertex b m,
        g (toVertexStar b m z : BubbleDiamondFractal b) * tentFunction b m z p := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hcontR : Continuous (fun y : BubbleDiamondFractal b ↦
      ∑ z : BDVertex b m, g (toVertexStar b m z : BubbleDiamondFractal b) * tentFunction b m z y) :=
    continuous_finset_sum' _ _ fun z _ ↦ continuous_const.mul (tentFunction_continuous b m z)
  refine congrFun (hdense.equalizer (continuous_extendFractal b _) hcontR (funext fun q ↦ ?_)) p
  dsimp only [Function.comp_apply, harmonicInterpolant]
  simp_rw [tentFunction_def]
  rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1]
  simp_rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1]
  refine Quotient.inductionOn q fun ⟨ℓ, w⟩ ↦ ?_
  change harmonicExtStar b m (restrictStar g ∘ toVertexStar b m) (toVertexStar b ℓ w) =
    ∑ z : BDVertex b m, g (toVertexStar b m z : BubbleDiamondFractal b) *
      harmonicExtStar b m (fun y ↦ if y = z then 1 else 0) (toVertexStar b ℓ w)
  by_cases hle : m ≤ ℓ
  · have hL := congrFun (harmonicExtStar_toVertexStar_ge b m ℓ hle
      (restrictStar g ∘ toVertexStar b m)) w
    have hR : ∀ z : BDVertex b m,
        harmonicExtStar b m (fun y ↦ if y = z then 1 else 0) (toVertexStar b ℓ w) =
          harmonicExtLe b m ℓ hle (fun y ↦ if y = z then 1 else 0) w := fun z ↦
      congrFun (harmonicExtStar_toVertexStar_ge b m ℓ hle _) w
    dsimp only [Function.comp_apply] at hL
    rw [hL]
    simp_rw [hR]
    rw [harmonicExtLe_linear_comb]
    congr 1
    ext y
    rw [Function.comp_apply, restrictStar_def]
    dsimp only
    simp
  · have hlt : ℓ ≤ m := by omega
    rw [← toVertexStar_embedLe b ℓ m hlt w, harmonicExtStar_toVertexStar]
    simp_rw [harmonicExtStar_toVertexStar]
    simp [restrictStar_def]

theorem harmonicInterpolant_abs_le {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    {h : BubbleDiamondFractal b → ℝ} {C : ℝ} (hC : ∀ q, |h q| ≤ C)
    (p : BubbleDiamondFractal b) :
    |harmonicInterpolant b m h p| ≤ C := by
  rw [harmonicInterpolant_eq_sum_tent hb m h p]
  calc
    |∑ z : BDVertex b m, h (toVertexStar b m z : BubbleDiamondFractal b) * tentFunction b m z p| ≤
        ∑ z : BDVertex b m,
          |h (toVertexStar b m z : BubbleDiamondFractal b) * tentFunction b m z p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : BDVertex b m, C * tentFunction b m z p := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m z p)]
      exact mul_le_mul_of_nonneg_right (hC _) (tentFunction_nonneg hb m z p)
    _ = C * ∑ z : BDVertex b m, tentFunction b m z p := by rw [← Finset.mul_sum]
    _ = C * 1 := by rw [sum_tentFunction_eq_one hb m p]
    _ = C := mul_one C

private theorem exists_embedStep_of_not_interior (b : ℕ) :
    (m : ℕ) → ∀ z : BDVertex b (m + 1),
      (∀ (w : Fin m → Fin (b + 2)) (j : Fin 2),
        (if j = 0 then cellWordVertex b m w (innerLeftVertex b 0)
         else cellWordVertex b m w (innerRightVertex b 0)) ≠ z) →
      ∃ v : BDVertex b m, embedStep b m v = z
  | 0, z => by
      refine Quotient.inductionOn z fun ⟨i, u⟩ hz ↦ ?_
      have hi_lt : i.val < b + 2 := i.2
      rcases u with ⟨u_val, hu_lt⟩
      interval_cases u_val
      · by_cases hi : i.val = b
        · have hif : i = ⟨b, by omega⟩ := Fin.ext hi
          rw [hif]; exact ⟨q1Vertex b 0, rfl⟩
        · by_cases hi2 : i.val = b + 1
          · have hif : i = ⟨b + 1, by omega⟩ := Fin.ext hi2
            exact False.elim (hz Fin.elim0 1 (by rw [hif]; rfl))
          · have hib : i.val < b := by omega
            exact False.elim (hz Fin.elim0 0 (cellMap_middle_q1 b 0 i hib).symm)
      · by_cases hi2 : i.val = b + 1
        · have hif : i = ⟨b + 1, by omega⟩ := Fin.ext hi2
          rw [hif]; exact ⟨q2Vertex b 0, rfl⟩
        · by_cases hi : i.val = b
          · have hif : i = ⟨b, by omega⟩ := Fin.ext hi
            exact False.elim (hz Fin.elim0 0 (by rw [hif]; rfl))
          · have hib : i.val < b := by omega
            exact False.elim (hz Fin.elim0 1 (cellMap_middle_q2 b 0 i hib).symm)
  | k + 1, z => by
      refine Quotient.inductionOn z fun ⟨i, u⟩ hz ↦ ?_
      obtain ⟨v₀, hv₀⟩ := exists_embedStep_of_not_interior b k u fun w' j h ↦ by
        rcases j with ⟨j_val, hj_lt⟩
        interval_cases j_val
        · have h' := hz (Fin.cons i w') ⟨0, hj_lt⟩
          have hr : (if (⟨0, hj_lt⟩ : Fin 2) = 0 then cellWordVertex b k w' (innerLeftVertex b 0)
            else cellWordVertex b k w' (innerRightVertex b 0)) =
            cellWordVertex b k w' (innerLeftVertex b 0) := rfl
          have hr' : (if (⟨0, hj_lt⟩ : Fin 2) = 0
              then cellWordVertex b (k + 1) (Fin.cons i w') (innerLeftVertex b 0)
              else cellWordVertex b (k + 1) (Fin.cons i w') (innerRightVertex b 0)) =
            cellMap b (k + 1) i (cellWordVertex b k w' (innerLeftVertex b 0)) := rfl
          rw [hr] at h
          rw [hr', h] at h'
          exact h' rfl
        · have h' := hz (Fin.cons i w') ⟨1, hj_lt⟩
          have hr : (if (⟨1, hj_lt⟩ : Fin 2) = 0 then cellWordVertex b k w' (innerLeftVertex b 0)
            else cellWordVertex b k w' (innerRightVertex b 0)) =
            cellWordVertex b k w' (innerRightVertex b 0) := rfl
          have hr' : (if (⟨1, hj_lt⟩ : Fin 2) = 0
              then cellWordVertex b (k + 1) (Fin.cons i w') (innerLeftVertex b 0)
              else cellWordVertex b (k + 1) (Fin.cons i w') (innerRightVertex b 0)) =
            cellMap b (k + 1) i (cellWordVertex b k w' (innerRightVertex b 0)) := rfl
          rw [hr] at h
          rw [hr', h] at h'
          exact h' rfl
      refine ⟨cellMap b k i v₀, ?_⟩
      change cellMap b (k + 1) i (embedStep b k v₀) = cellMap b (k + 1) i u
      rw [hv₀]

theorem harmonicInterpolant_diff_eq_sum_interior {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (g : BubbleDiamondFractal b → ℝ) (p : BubbleDiamondFractal b) :
    harmonicInterpolant b (m + 1) g p - harmonicInterpolant b m g p =
      ∑ w : Fin m → Fin (b + 2),
        let x1 := cellWordVertex b m w (innerLeftVertex b 0)
        let x2 := cellWordVertex b m w (innerRightVertex b 0)
        (g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) -
          harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b)) *
            tentFunction b (m + 1) x1 p +
        (g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) -
          harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b)) *
            tentFunction b (m + 1) x2 p := by
  have hgm_rep : harmonicInterpolant b m g p =
      ∑ z : BDVertex b (m + 1),
        harmonicInterpolant b m g (toVertexStar b (m + 1) z : BubbleDiamondFractal b) *
          tentFunction b (m + 1) z p := by
    have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
    have hcontR : Continuous (fun y : BubbleDiamondFractal b ↦
        ∑ z : BDVertex b (m + 1),
          harmonicInterpolant b m g (toVertexStar b (m + 1) z : BubbleDiamondFractal b) *
            tentFunction b (m + 1) z y) :=
      continuous_finset_sum' _ _ fun z _ ↦
        continuous_const.mul (tentFunction_continuous b (m + 1) z)
    refine congrFun (hdense.equalizer (continuous_extendFractal b _) hcontR (funext fun q ↦ ?_)) p
    dsimp only [Function.comp_apply, harmonicInterpolant]
    simp_rw [tentFunction_def]
    rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1]
    simp_rw [extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb (m + 1) _).1]
    have hsplit_ext : ∀ (ℓ : ℕ) (hle : m + 1 ≤ ℓ) (hmℓ : m ≤ ℓ) (w : BDVertex b ℓ),
        harmonicExtLe b m ℓ hmℓ (restrictStar g ∘ toVertexStar b m) w =
          harmonicExtLe b (m + 1) ℓ hle
            (harmonicExtLe b m (m + 1) (Nat.le_succ m)
              (restrictStar g ∘ toVertexStar b m)) w := by
      intro ℓ
      induction ℓ with
      | zero => intro hle; omega
      | succ k ih =>
          intro hle hmℓ w
          by_cases hk : m + 1 ≤ k
          · rw [harmonicExtLe_succ_right b m k (Nat.le_of_succ_le hk) hmℓ,
              harmonicExtLe_succ_right b (m + 1) k hk hle]
            have hfun : harmonicExtLe b m k (Nat.le_of_succ_le hk)
                (restrictStar g ∘ toVertexStar b m) =
                harmonicExtLe b (m + 1) k hk
                  (harmonicExtLe b m (m + 1) (Nat.le_succ m)
                    (restrictStar g ∘ toVertexStar b m)) :=
              funext (ih hk (Nat.le_of_succ_le hk))
            rw [hfun]
          · obtain ⟨rfl⟩ : m = k := by omega
            simp
    refine Quotient.inductionOn q fun ⟨ℓ, w⟩ ↦ ?_
    change harmonicExtStar b m (restrictStar g ∘ toVertexStar b m) (toVertexStar b ℓ w) =
      ∑ z : BDVertex b (m + 1),
        harmonicExtStar b m (restrictStar g ∘ toVertexStar b m) (toVertexStar b (m + 1) z) *
          harmonicExtStar b (m + 1) (fun y ↦ if y = z then 1 else 0) (toVertexStar b ℓ w)
    by_cases hle : m + 1 ≤ ℓ
    · have hmℓ : m ≤ ℓ := Nat.le_of_succ_le hle
      have hL := congrFun (harmonicExtStar_toVertexStar_ge b m ℓ hmℓ
        (restrictStar g ∘ toVertexStar b m)) w
      have hR : ∀ z : BDVertex b (m + 1),
          harmonicExtStar b (m + 1) (fun y ↦ if y = z then 1 else 0) (toVertexStar b ℓ w) =
            harmonicExtLe b (m + 1) ℓ hle (fun y ↦ if y = z then 1 else 0) w := fun z ↦
        congrFun (harmonicExtStar_toVertexStar_ge b (m + 1) ℓ hle _) w
      dsimp only [Function.comp_apply] at hL
      rw [hL]
      simp_rw [hR]
      rw [hsplit_ext ℓ hle hmℓ w]
      have hcoeff : ∀ z : BDVertex b (m + 1),
          harmonicExtStar b m (restrictStar g ∘ toVertexStar b m) (toVertexStar b (m + 1) z) =
            harmonicExtLe b m (m + 1) (Nat.le_succ m) (restrictStar g ∘ toVertexStar b m) z :=
        fun z ↦ congrFun (harmonicExtStar_toVertexStar_ge b m (m + 1) (Nat.le_succ m) _) z
      simp_rw [hcoeff]
      rw [harmonicExtLe_linear_comb]
      congr 1
      ext y
      simp
    · have hlt : ℓ ≤ m + 1 := by omega
      rw [← toVertexStar_embedLe b ℓ (m + 1) hlt w]
      simp_rw [harmonicExtStar_toVertexStar]
      simp
  rw [harmonicInterpolant_eq_sum_tent hb (m + 1) g p, hgm_rep, ← Finset.sum_sub_distrib]
  let emb : (Fin m → Fin (b + 2)) × Fin 2 ↪ BDVertex b (m + 1) :=
    ⟨fun a ↦ if a.2 = 0 then cellWordVertex b m a.1 (innerLeftVertex b 0)
      else cellWordVertex b m a.1 (innerRightVertex b 0), by
      rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ h
      fin_cases j₁ <;> fin_cases j₂
      · dsimp only at h
        have hw := (cellWordVertex_injective' b m (innerLeftVertex_ne_q1_succ b 0)
          (innerLeftVertex_ne_q2_succ b 0) (innerLeftVertex_ne_q1_succ b 0)
          (innerLeftVertex_ne_q2_succ b 0) h).1
        exact Prod.ext hw rfl
      · dsimp only at h
        have hv := (cellWordVertex_injective' b m (innerLeftVertex_ne_q1_succ b 0)
          (innerLeftVertex_ne_q2_succ b 0) (innerRightVertex_ne_q1_succ b 0)
          (innerRightVertex_ne_q2_succ b 0) h).2
        exact False.elim (innerLeftVertex_ne_innerRightVertex b 0 hv)
      · dsimp only at h
        have hv := (cellWordVertex_injective' b m (innerRightVertex_ne_q1_succ b 0)
          (innerRightVertex_ne_q2_succ b 0) (innerLeftVertex_ne_q1_succ b 0)
          (innerLeftVertex_ne_q2_succ b 0) h).2
        exact False.elim (innerLeftVertex_ne_innerRightVertex b 0 hv.symm)
      · dsimp only at h
        have hw := (cellWordVertex_injective' b m (innerRightVertex_ne_q1_succ b 0)
          (innerRightVertex_ne_q2_succ b 0) (innerRightVertex_ne_q1_succ b 0)
          (innerRightVertex_ne_q2_succ b 0) h).1
        exact Prod.ext hw rfl⟩
  have hvanish : ∀ z : BDVertex b (m + 1), z ∉ Finset.univ.image emb →
      g (toVertexStar b (m + 1) z : BubbleDiamondFractal b) * tentFunction b (m + 1) z p -
        harmonicInterpolant b m g (toVertexStar b (m + 1) z : BubbleDiamondFractal b) *
          tentFunction b (m + 1) z p = 0 := by
    intro z hz
    obtain ⟨v, rfl⟩ := exists_embedStep_of_not_interior b m z fun w j h ↦
      hz (Finset.mem_image.mpr ⟨(w, j), Finset.mem_univ _, h⟩)
    rw [toVertexStar_embedStep, harmonicInterpolant_toVertexStar hb m g v, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
    (fun z _ hz ↦ hvanish z hz)]
  rw [Finset.sum_image (fun a _ c _ h ↦ emb.injective h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fin.sum_univ_two]
  have he0 : emb (w, 0) = cellWordVertex b m w (innerLeftVertex b 0) := rfl
  have he1 : emb (w, 1) = cellWordVertex b m w (innerRightVertex b 0) := rfl
  rw [he0, he1]
  dsimp only
  ring

private theorem edgeWordSplit_spec (b : ℕ) :
    (m : ℕ) → ∀ e : BDEdge b (m + 1),
      let p := (edgeFunEquiv b (m + 1)) e
      let w : Fin m → Fin (b + 2) := fun k ↦ p k.castSucc
      let j : Fin (b + 2) := p (Fin.last m)
      bdSrc b (m + 1) e = cellWordVertex b m w (cellMap b 0 j (q1Vertex b 0)) ∧
      bdDst b (m + 1) e = cellWordVertex b m w (cellMap b 0 j (q2Vertex b 0))
  | 0, (j, ()) => ⟨rfl, rfl⟩
  | k + 1, (i, d) => by
      have ih := edgeWordSplit_spec b k d
      dsimp only at ih ⊢
      refine ⟨?_, ?_⟩
      · change cellMap b (k + 1) i (bdSrc b (k + 1) d) =
          cellMap b (k + 1) i (cellWordVertex b k _ _)
        rw [ih.1]
        rfl
      · change cellMap b (k + 1) i (bdDst b (k + 1) d) =
          cellMap b (k + 1) i (cellWordVertex b k _ _)
        rw [ih.2]
        rfl

theorem energyForm_tentFunction_inner {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (w : Fin m → Fin (b + 2)) {φ : BDVertexStar b → ℝ} (hφ : HasFiniteEnergy b φ) :
    energyForm b
      (harmonicExtStar b (m + 1)
        (fun y ↦ if y = cellWordVertex b m w (innerLeftVertex b 0) then 1 else 0))
      φ =
    (renormConst b) ^ (-((m + 1 : ℕ) : ℤ)) *
      ((φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0))) -
          φ (toVertexStar b (m + 1) (cellWordVertex b m w (q1Vertex b 1)))) +
        (b : ℝ) *
          (φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0))) -
            φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerRightVertex b 0))))) ∧
    energyForm b
      (harmonicExtStar b (m + 1)
        (fun y ↦ if y = cellWordVertex b m w (innerRightVertex b 0) then 1 else 0))
      φ =
    (renormConst b) ^ (-((m + 1 : ℕ) : ℤ)) *
      ((b : ℝ) *
          (φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerRightVertex b 0))) -
            φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerLeftVertex b 0)))) +
        (φ (toVertexStar b (m + 1) (cellWordVertex b m w (innerRightVertex b 0))) -
          φ (toVertexStar b (m + 1) (cellWordVertex b m w (q2Vertex b 1))))) := by
  set x1 := cellWordVertex b m w (innerLeftVertex b 0)
  set x2 := cellWordVertex b m w (innerRightVertex b 0)
  set y1 := cellWordVertex b m w (q1Vertex b 1)
  set y2 := cellWordVertex b m w (q2Vertex b 1)
  have hx1_q1 := innerLeftVertex_ne_q1_succ b 0
  have hx1_q2 := innerLeftVertex_ne_q2_succ b 0
  have hx2_q1 := innerRightVertex_ne_q1_succ b 0
  have hx2_q2 := innerRightVertex_ne_q2_succ b 0
  have hx12 : innerLeftVertex b 0 ≠ innerRightVertex b 0 := innerLeftVertex_ne_innerRightVertex b 0
  have hcard_mid : (Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b)).card = b := by
    have heq_map : Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b) =
        (Finset.univ : Finset (Fin b)).map
          ⟨fun k : Fin b ↦ ⟨k.val, by omega⟩, fun a b' h ↦
            Fin.ext (congrArg (fun x : Fin (b + 2) ↦ x.val) h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
      rintro ⟨k, rfl⟩
      exact k.2
    rw [heq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsplit_sum : ∀ (target : BDVertex b (m + 1)),
      ∑ e : BDEdge b (m + 1),
        ((if bdSrc b (m + 1) e = target then (1 : ℝ) else 0) -
          (if bdDst b (m + 1) e = target then 1 else 0)) *
        ((φ ∘ toVertexStar b (m + 1)) (bdSrc b (m + 1) e) -
          (φ ∘ toVertexStar b (m + 1)) (bdDst b (m + 1) e)) =
      ∑ w' : Fin m → Fin (b + 2), ∑ j : Fin (b + 2),
        let s := cellWordVertex b m w' (cellMap b 0 j (q1Vertex b 0))
        let d := cellWordVertex b m w' (cellMap b 0 j (q2Vertex b 0))
        ((if s = target then (1 : ℝ) else 0) - (if d = target then 1 else 0)) *
          (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d)) := by
    intro target
    have h1 : ∑ e : BDEdge b (m + 1),
        ((if bdSrc b (m + 1) e = target then (1 : ℝ) else 0) -
          (if bdDst b (m + 1) e = target then 1 else 0)) *
        ((φ ∘ toVertexStar b (m + 1)) (bdSrc b (m + 1) e) -
          (φ ∘ toVertexStar b (m + 1)) (bdDst b (m + 1) e)) =
        ∑ p : Fin (m + 1) → Fin (b + 2),
          let w' : Fin m → Fin (b + 2) := fun k ↦ p k.castSucc
          let j : Fin (b + 2) := p (Fin.last m)
          let s := cellWordVertex b m w' (cellMap b 0 j (q1Vertex b 0))
          let d := cellWordVertex b m w' (cellMap b 0 j (q2Vertex b 0))
          ((if s = target then (1 : ℝ) else 0) - (if d = target then 1 else 0)) *
            (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d)) := by
      refine Fintype.sum_equiv (edgeFunEquiv b (m + 1)) _ _ fun e ↦ ?_
      have hsp := edgeWordSplit_spec b m e
      dsimp only at hsp ⊢
      rw [hsp.1, hsp.2]
      rfl
    have h2 : (∑ p : Fin (m + 1) → Fin (b + 2),
        let w' : Fin m → Fin (b + 2) := fun k ↦ p k.castSucc
        let j : Fin (b + 2) := p (Fin.last m)
        let s := cellWordVertex b m w' (cellMap b 0 j (q1Vertex b 0))
        let d := cellWordVertex b m w' (cellMap b 0 j (q2Vertex b 0))
        ((if s = target then (1 : ℝ) else 0) - (if d = target then 1 else 0)) *
          (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) =
        ∑ q : (Fin m → Fin (b + 2)) × Fin (b + 2),
          let s := cellWordVertex b m q.1 (cellMap b 0 q.2 (q1Vertex b 0))
          let d := cellWordVertex b m q.1 (cellMap b 0 q.2 (q2Vertex b 0))
          ((if s = target then (1 : ℝ) else 0) - (if d = target then 1 else 0)) *
            (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d)) := by
      refine Fintype.sum_equiv
        { toFun := fun p ↦ (fun k ↦ p k.castSucc, p (Fin.last m))
          invFun := fun q ↦ Fin.snoc q.1 q.2
          left_inv := fun p ↦ Fin.snoc_init_self p
          right_inv := fun ⟨w', j⟩ ↦ by ext k <;> simp } _ _ fun p ↦ rfl
    rw [h1, h2, Fintype.sum_prod_type]
  have hsplit_j : ∀ (f_j : Fin (b + 2) → ℝ),
      ∑ j : Fin (b + 2), f_j j =
        f_j ⟨b, by omega⟩ + f_j ⟨b + 1, by omega⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b), f_j j := by
    intro f_j
    have hdisj : Disjoint ({⟨b, by omega⟩, ⟨b + 1, by omega⟩} : Finset (Fin (b + 2)))
        (Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      rcases hj1 with rfl | rfl <;> dsimp at hj2 <;> omega
    have hunion : ({⟨b, by omega⟩, ⟨b + 1, by omega⟩} : Finset (Fin (b + 2))) ∪
        Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases h1 : j.val = b
      · exact Or.inl (Or.inl (Fin.ext h1))
      · by_cases h2 : j.val = b + 1
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr (by have := j.2; omega)
    nth_rw 1 [← hunion]
    rw [Finset.sum_union hdisj,
      Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  refine ⟨?_, ?_⟩
  · rw [energyForm_harmonicExtStar hb (m + 1) _ hφ, energyFormLevel_eq_sum]
    congr 1
    rw [hsplit_sum, Finset.sum_eq_single w]
    · rw [hsplit_j]
      have hy1_x1 : y1 ≠ x1 := cellWordVertex_ne_of_ne b m w w hx1_q1.symm hx1_q1 hx1_q2
      have hx2_x1 : x2 ≠ x1 := cellWordVertex_ne_of_ne b m w w hx12.symm hx1_q1 hx1_q2
      have hy2_x1 : y2 ≠ x1 := cellWordVertex_ne_of_ne b m w w hx1_q2.symm hx1_q1 hx1_q2
      have hterm_b :
          (let s := cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0))
           ((if s = x1 then (1 : ℝ) else 0) - (if d = x1 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) =
          φ (toVertexStar b (m + 1) x1) - φ (toVertexStar b (m + 1) y1) := by
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0)) = y1 := rfl
        have hd_eq : cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0)) = x1 := rfl
        rw [hs_eq, hd_eq]
        simp [hy1_x1]
      have hterm_b1 :
          (let s := cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0))
           ((if s = x1 then (1 : ℝ) else 0) - (if d = x1 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) = 0 := by
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0)) = x2 := rfl
        have hd_eq : cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0)) = y2 := rfl
        rw [hs_eq, hd_eq]
        simp [hx2_x1, hy2_x1]
      have hterm_mid : ∀ j ∈ Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b),
          (let s := cellWordVertex b m w (cellMap b 0 j (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 j (q2Vertex b 0))
           ((if s = x1 then (1 : ℝ) else 0) - (if d = x1 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) =
          φ (toVertexStar b (m + 1) x1) - φ (toVertexStar b (m + 1) x2) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 j (q1Vertex b 0)) = x1 := by
          dsimp only [x1]; rw [cellMap_middle_q1 b 0 j hj]
        have hd_eq : cellWordVertex b m w (cellMap b 0 j (q2Vertex b 0)) = x2 := by
          dsimp only [x2]; rw [cellMap_middle_q2 b 0 j hj]
        rw [hs_eq, hd_eq]
        simp [hx2_x1]
      rw [hterm_b, hterm_b1, Finset.sum_congr rfl hterm_mid, Finset.sum_const, hcard_mid,
        nsmul_eq_mul]
      ring
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only
      have hjlt : j.val < b + 2 := j.2
      have hs_ne : cellWordVertex b m w' (cellMap b 0 j (q1Vertex b 0)) ≠ x1 := by
        by_cases hj : j.val < b
        · rw [cellMap_middle_q1 b 0 j hj]
          exact fun h ↦ hw' (cellWordVertex_injective' b m hx1_q1 hx1_q2 hx1_q1 hx1_q2 h).1
        · by_cases hjb : j.val = b
          · have hjf : j = ⟨b, by omega⟩ := Fin.ext hjb
            rw [hjf]; exact cellWordVertex_ne_of_ne b m w' w hx1_q1.symm hx1_q1 hx1_q2
          · have hjb1 : j = ⟨b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjb1]; exact cellWordVertex_ne_of_ne b m w' w hx12.symm hx1_q1 hx1_q2
      have hd_ne : cellWordVertex b m w' (cellMap b 0 j (q2Vertex b 0)) ≠ x1 := by
        by_cases hj : j.val < b
        · rw [cellMap_middle_q2 b 0 j hj]
          exact cellWordVertex_ne_of_ne b m w' w hx12.symm hx1_q1 hx1_q2
        · by_cases hjb : j.val = b
          · have hjf : j = ⟨b, by omega⟩ := Fin.ext hjb
            rw [hjf]
            exact fun h ↦ hw' (cellWordVertex_injective' b m hx1_q1 hx1_q2 hx1_q1 hx1_q2 h).1
          · have hjb1 : j = ⟨b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjb1]; exact cellWordVertex_ne_of_ne b m w' w hx1_q2.symm hx1_q1 hx1_q2
      simp [hs_ne, hd_ne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [energyForm_harmonicExtStar hb (m + 1) _ hφ, energyFormLevel_eq_sum]
    congr 1
    rw [hsplit_sum, Finset.sum_eq_single w]
    · rw [hsplit_j]
      have hy1_x2 : y1 ≠ x2 := cellWordVertex_ne_of_ne b m w w hx2_q1.symm hx2_q1 hx2_q2
      have hx1_x2 : x1 ≠ x2 := cellWordVertex_ne_of_ne b m w w hx12 hx2_q1 hx2_q2
      have hy2_x2 : y2 ≠ x2 := cellWordVertex_ne_of_ne b m w w hx2_q2.symm hx2_q1 hx2_q2
      have hterm_b :
          (let s := cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0))
           ((if s = x2 then (1 : ℝ) else 0) - (if d = x2 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) = 0 := by
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0)) = y1 := rfl
        have hd_eq : cellWordVertex b m w (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0)) = x1 := rfl
        rw [hs_eq, hd_eq]
        simp [hy1_x2, hx1_x2]
      have hterm_b1 :
          (let s := cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0))
           ((if s = x2 then (1 : ℝ) else 0) - (if d = x2 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) =
          φ (toVertexStar b (m + 1) x2) - φ (toVertexStar b (m + 1) y2) := by
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0)) = x2 := rfl
        have hd_eq : cellWordVertex b m w (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0)) = y2 := rfl
        rw [hs_eq, hd_eq]
        simp [hy2_x2]
      have hterm_mid : ∀ j ∈ Finset.univ.filter (fun j : Fin (b + 2) ↦ j.val < b),
          (let s := cellWordVertex b m w (cellMap b 0 j (q1Vertex b 0))
           let d := cellWordVertex b m w (cellMap b 0 j (q2Vertex b 0))
           ((if s = x2 then (1 : ℝ) else 0) - (if d = x2 then 1 else 0)) *
             (φ (toVertexStar b (m + 1) s) - φ (toVertexStar b (m + 1) d))) =
          φ (toVertexStar b (m + 1) x2) - φ (toVertexStar b (m + 1) x1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp only
        have hs_eq : cellWordVertex b m w (cellMap b 0 j (q1Vertex b 0)) = x1 := by
          dsimp only [x1]; rw [cellMap_middle_q1 b 0 j hj]
        have hd_eq : cellWordVertex b m w (cellMap b 0 j (q2Vertex b 0)) = x2 := by
          dsimp only [x2]; rw [cellMap_middle_q2 b 0 j hj]
        rw [hs_eq, hd_eq]
        simp [hx1_x2]
      rw [hterm_b, hterm_b1, Finset.sum_congr rfl hterm_mid, Finset.sum_const, hcard_mid,
        nsmul_eq_mul]
      ring
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only
      have hjlt : j.val < b + 2 := j.2
      have hs_ne : cellWordVertex b m w' (cellMap b 0 j (q1Vertex b 0)) ≠ x2 := by
        by_cases hj : j.val < b
        · rw [cellMap_middle_q1 b 0 j hj]
          exact cellWordVertex_ne_of_ne b m w' w hx12 hx2_q1 hx2_q2
        · by_cases hjb : j.val = b
          · have hjf : j = ⟨b, by omega⟩ := Fin.ext hjb
            rw [hjf]; exact cellWordVertex_ne_of_ne b m w' w hx2_q1.symm hx2_q1 hx2_q2
          · have hjb1 : j = ⟨b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjb1]
            exact fun h ↦ hw' (cellWordVertex_injective' b m hx2_q1 hx2_q2 hx2_q1 hx2_q2 h).1
      have hd_ne : cellWordVertex b m w' (cellMap b 0 j (q2Vertex b 0)) ≠ x2 := by
        by_cases hj : j.val < b
        · rw [cellMap_middle_q2 b 0 j hj]
          exact fun h ↦ hw' (cellWordVertex_injective' b m hx2_q1 hx2_q2 hx2_q1 hx2_q2 h).1
        · by_cases hjb : j.val = b
          · have hjf : j = ⟨b, by omega⟩ := Fin.ext hjb
            rw [hjf]; exact cellWordVertex_ne_of_ne b m w' w hx12 hx2_q1 hx2_q2
          · have hjb1 : j = ⟨b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjb1]; exact cellWordVertex_ne_of_ne b m w' w hx2_q2.symm hx2_q1 hx2_q2
      simp [hs_ne, hd_ne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

theorem harmonicInterpolant_cellWordVertex {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (w : Fin m → Fin (b + 2)) (g : BubbleDiamondFractal b → ℝ) :
    let x1 := cellWordVertex b m w (innerLeftVertex b 0)
    let x2 := cellWordVertex b m w (innerRightVertex b 0)
    let y1 := cellWordVertex b m w (q1Vertex b 1)
    let y2 := cellWordVertex b m w (q2Vertex b 1)
    harmonicInterpolant b m g (toVertexStar b (m + 1) x1 : BubbleDiamondFractal b) =
      (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) *
          g (toVertexStar b (m + 1) y1 : BubbleDiamondFractal b) +
        ((b : ℝ) / (2 * (b : ℝ) + 1)) *
          g (toVertexStar b (m + 1) y2 : BubbleDiamondFractal b) ∧
    harmonicInterpolant b m g (toVertexStar b (m + 1) x2 : BubbleDiamondFractal b) =
      ((b : ℝ) / (2 * (b : ℝ) + 1)) *
          g (toVertexStar b (m + 1) y1 : BubbleDiamondFractal b) +
        (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) *
          g (toVertexStar b (m + 1) y2 : BubbleDiamondFractal b) := by
  dsimp only
  have hcell : ∀ (k : ℕ) (wk : Fin k → Fin (b + 2)) (v : BDVertex b 1),
      (toVertexStar b (k + 1) (cellWordVertex b k wk v) : BubbleDiamondFractal b) =
        wordMap b (edgeWord b k ((edgeFunEquiv b k).symm wk))
          (toVertexStar b 1 v : BubbleDiamondFractal b) := by
    intro k wk v
    have hstar : toVertexStar b (k + 1) (cellWordVertex b k wk v) =
        wordMapStar b (edgeWord b k ((edgeFunEquiv b k).symm wk)) (toVertexStar b 1 v) := by
      rw [edgeWord_eq_ofFn, Equiv.apply_symm_apply]
      induction k with
      | zero => rfl
      | succ k' ih =>
          rw [cellWordVertex_succ, List.ofFn_succ, wordMapStar_cons,
            ← cellMapStar_toVertexStar, ih (Fin.tail wk)]
          rfl
    rw [hstar, wordMap_coe hb]
  have hsymm : ∀ (k : ℕ) (wk : Fin (k + 1) → Fin (b + 2)),
      (edgeFunEquiv b (k + 1)).symm wk = (wk 0, (edgeFunEquiv b k).symm (Fin.tail wk)) := by
    intro k wk
    apply (edgeFunEquiv b (k + 1)).injective
    rw [Equiv.apply_symm_apply]
    refine funext fun i ↦ Fin.cases rfl (fun j ↦ ?_) i
    change wk j.succ =
      (Fin.cons (wk 0) (edgeFunEquiv b k ((edgeFunEquiv b k).symm (Fin.tail wk))) :
        Fin (k + 1) → Fin (b + 2)) j.succ
    rw [Equiv.apply_symm_apply, Fin.cons_succ]
    rfl
  have hsrc : (toVertexStar b m (bdSrc b m ((edgeFunEquiv b m).symm w)) : BubbleDiamondFractal b) =
      (toVertexStar b (m + 1) (cellWordVertex b m w (q1Vertex b 1)) : BubbleDiamondFractal b) := by
    have hq : ∀ (k : ℕ) (wk : Fin k → Fin (b + 2)),
        cellWordVertex b k wk (q1Vertex b 1) =
          embedStep b k (bdSrc b k ((edgeFunEquiv b k).symm wk)) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
          intro wk
          rw [hsymm k' wk]
          change cellMap b (k' + 1) (wk 0) (cellWordVertex b k' (Fin.tail wk) (q1Vertex b 1)) =
            cellMap b (k' + 1) (wk 0)
              (embedStep b k' (bdSrc b k' ((edgeFunEquiv b k').symm (Fin.tail wk))))
          rw [ih (Fin.tail wk)]
    rw [hq m w, toVertexStar_embedStep]
  have hdst : (toVertexStar b m (bdDst b m ((edgeFunEquiv b m).symm w)) : BubbleDiamondFractal b) =
      (toVertexStar b (m + 1) (cellWordVertex b m w (q2Vertex b 1)) : BubbleDiamondFractal b) := by
    have hq : ∀ (k : ℕ) (wk : Fin k → Fin (b + 2)),
        cellWordVertex b k wk (q2Vertex b 1) =
          embedStep b k (bdDst b k ((edgeFunEquiv b k).symm wk)) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
          intro wk
          rw [hsymm k' wk]
          change cellMap b (k' + 1) (wk 0) (cellWordVertex b k' (Fin.tail wk) (q2Vertex b 1)) =
            cellMap b (k' + 1) (wk 0)
              (embedStep b k' (bdDst b k' ((edgeFunEquiv b k').symm (Fin.tail wk))))
          rw [ih (Fin.tail wk)]
    rw [hq m w, toVertexStar_embedStep]
  have hq12 : q1Vertex b 0 ≠ q2Vertex b 0 := q1Vertex_ne_q2Vertex b 0
  have hb01_L :
      harmonicBasis01 b (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
        ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis01_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) (innerLeftVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0) (innerLeftVertex b 0) = _
    rw [cellHarmonicExt_zero_innerLeft]
    simp [hq12.symm]
  have hb02_L :
      harmonicBasis02 b (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
        (b : ℝ) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis02_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) (innerLeftVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0) (innerLeftVertex b 0) = _
    rw [cellHarmonicExt_zero_innerLeft]
    simp [hq12, renormConst_def]
  have hb01_R :
      harmonicBasis01 b (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
        (b : ℝ) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis01_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0)) (innerRightVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0
      (fun y ↦ if y = q1Vertex b 0 then 1 else 0) (innerRightVertex b 0) = _
    rw [cellHarmonicExt_zero_innerRight]
    simp [hq12.symm, renormConst_def]
  have hb02_R :
      harmonicBasis02 b (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
        ((b : ℝ) + 1) / (2 * (b : ℝ) + 1) := by
    rw [harmonicBasis02_def, tentFunction_def,
      extendFractal_coe hb (graphEnergy_harmonicExtStar hb 0 _).1]
    have hge := congrFun (harmonicExtStar_toVertexStar_ge b 0 1 (Nat.zero_le 1)
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0)) (innerRightVertex b 0)
    dsimp only [Function.comp_apply] at hge
    rw [hge]
    change cellHarmonicExt b 0
      (fun y ↦ if y = q2Vertex b 0 then 1 else 0) (innerRightVertex b 0) = _
    rw [cellHarmonicExt_zero_innerRight]
    simp [hq12]
  refine ⟨?_, ?_⟩
  · unfold harmonicInterpolant
    rw [hcell m w, harmonicExtStar_wordMap hb m _ ((edgeFunEquiv b m).symm w), hb01_L, hb02_L]
    dsimp only [Function.comp_apply]
    rw [restrictStar_def]
    dsimp only
    rw [hsrc, hdst]; ring
  · unfold harmonicInterpolant
    rw [hcell m w, harmonicExtStar_wordMap hb m _ ((edgeFunEquiv b m).symm w), hb01_R, hb02_R]
    dsimp only [Function.comp_apply]
    rw [restrictStar_def]
    dsimp only
    rw [hsrc, hdst]; ring

end Papers.arxiv_2411_16881
