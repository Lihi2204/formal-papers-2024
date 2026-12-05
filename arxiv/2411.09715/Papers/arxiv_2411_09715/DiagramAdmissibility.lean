module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.PolygonConstraints

/-!
# Diagram Symmetries, Bicolored Degree $C$, and Five-Vortex Admissibility

This module bridges the analytical singular-sequence constraints of Sections 3–4 to the
combinatorial classification of Section 5 (`\label{sec:matrixrules}`, lines 768–1370) of Xiang Yu
and Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar Five-vortex
Problem* (`arXiv:2411.09715`):

* **Permutation and color-swap symmetry** (`ExtendedConfig.permute`, `IsExtendedSolution.permute`,
  `SingularSequence.permute`, `TwoColoredDiagram.permute`, `TwoColoredDiagram.act`, `DiagramIso`):
  relabelling the $N$ vortices by $S_N$ and exchanging $z \leftrightarrow w$ preserves singular
  sequences with nonzero real vorticities and defines an equivalence relation on
  `TwoColoredDiagram N`.
* **Bicolored vertices and maximal stroke count $C$** (`TwoColoredDiagram.isBicoloredVertex`,
  `TwoColoredDiagram.maxBicoloredStrokes`, lines 780–785): $C$ is invariant under `DiagramIso`,
  never takes the value $1$, and satisfies $C \in \{0, 2, 3, 4, 5, 6, 7, 8\}$ on `Fin 5`.
* **Decidable five-vortex admissibility predicate** (`AdmissibleFiveVortexDiagram`) and **Analytical
  Soundness Theorem** (`SingularSequence.admissible_five_vortex_diagram`): every singular sequence
  of the planar five-vortex problem with nonzero real vorticities produces a diagram satisfying
  `AdmissibleFiveVortexDiagram S.diagram = true`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Permutations of Extended Configurations and Singular Sequences -/

/-- Relabel the $N$ vortices of an `ExtendedConfig N` along $\sigma \in S_N$. -/
def ExtendedConfig.permute {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Q : ExtendedConfig N) : ExtendedConfig N where
  z i := Q.z (σ i)
  w i := Q.w (σ i)
  Z j k := Q.Z (σ j) (σ k)
  W j k := Q.W (σ j) (σ k)

@[simp]
theorem ExtendedConfig.permute_z {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (i : Fin N) : (Q.permute σ).z i = Q.z (σ i) := rfl

@[simp]
theorem ExtendedConfig.permute_w {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (i : Fin N) : (Q.permute σ).w i = Q.w (σ i) := rfl

@[simp]
theorem ExtendedConfig.permute_Z {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (j k : Fin N) : (Q.permute σ).Z j k = Q.Z (σ j) (σ k) := rfl

@[simp]
theorem ExtendedConfig.permute_W {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (j k : Fin N) : (Q.permute σ).W j k = Q.W (σ j) (σ k) := rfl

@[simp]
theorem ExtendedConfig.permute_zDiff {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (j k : Fin N) : (Q.permute σ).zDiff j k = Q.zDiff (σ j) (σ k) := rfl

@[simp]
theorem ExtendedConfig.permute_wDiff {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N)
    (j k : Fin N) : (Q.permute σ).wDiff j k = Q.wDiff (σ j) (σ k) := rfl

theorem ExtendedConfig.permute_swapZW {N : ℕ} (σ : Equiv.Perm (Fin N)) (Q : ExtendedConfig N) :
    (Q.permute σ).swapZW = Q.swapZW.permute σ := rfl

theorem ExtendedConfig.permute_one {N : ℕ} (Q : ExtendedConfig N) :
    Q.permute 1 = Q := by
  cases Q; rfl

theorem ExtendedConfig.permute_permute {N : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin N))
    (Q : ExtendedConfig N) :
    (Q.permute σ₁).permute σ₂ = Q.permute (σ₁ * σ₂) := by
  cases Q; rfl

/-- Relabelling vortices by $\sigma \in S_N$ maps solutions of System (6) for $\Gamma$ to solutions
for $\Gamma \circ \sigma$. -/
theorem IsExtendedSolution.permute {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} {Q : ExtendedConfig N}
    (σ : Equiv.Perm (Fin N)) (hQ : IsExtendedSolution Γ Λ Q) :
    IsExtendedSolution (Γ ∘ σ) Λ (Q.permute σ) where
  norm_lambda := hQ.norm_lambda
  eq_z n := by
    simp only [ExtendedConfig.permute_z, ExtendedConfig.permute_Z, Function.comp_apply]
    rw [hQ.eq_z (σ n)]
    refine Finset.sum_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun k hk ↦ ⟨σ k, ?_, σ.symm_apply_apply k⟩) (fun j _ ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro heq
      exact hj (by simpa using congrArg σ heq)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact σ.injective.ne hk
    · simp only [Equiv.apply_symm_apply]
  eq_w n := by
    simp only [ExtendedConfig.permute_w, ExtendedConfig.permute_W, Function.comp_apply]
    rw [hQ.eq_w (σ n)]
    refine Finset.sum_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun k hk ↦ ⟨σ k, ?_, σ.symm_apply_apply k⟩) (fun j _ ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro heq
      exact hj (by simpa using congrArg σ heq)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact σ.injective.ne hk
    · simp only [Equiv.apply_symm_apply]
  mul_wDiff j k hjk := hQ.mul_wDiff_of_ne (σ.injective.ne hjk.ne)
  mul_zDiff j k hjk := hQ.mul_zDiff_of_ne (σ.injective.ne hjk.ne)
  skew_Z j k := hQ.skew_Z (σ j) (σ k)
  skew_W j k := hQ.skew_W (σ j) (σ k)

theorem IsExtendedSolution.normZ_permute {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} {Q : ExtendedConfig N}
    (σ : Equiv.Perm (Fin N)) (hQ : IsExtendedSolution Γ Λ Q) :
    (Q.permute σ).normZ = Q.normZ := by
  have hle : ∀ {Γ' : Fin N → ℝ} {Q' : ExtendedConfig N}, IsExtendedSolution Γ' Λ Q' →
      ∀ τ : Equiv.Perm (Fin N), (Q'.permute τ).normZ ≤ Q'.normZ := fun {Γ' Q'} hQ' τ ↦
    (Q'.permute τ).normZ_le_of_forall Q'.normZ_nonneg
      (fun n ↦ Q'.norm_z_le_normZ (τ n))
      (fun j k _ ↦ hQ'.norm_Z_le_normZ (τ j) (τ k))
  apply le_antisymm (hle hQ σ)
  have hrev := hle (hQ.permute σ) σ.symm
  have hcomp : σ * σ.symm = 1 := by ext x; simp
  rwa [Q.permute_permute, hcomp, Q.permute_one] at hrev

theorem IsExtendedSolution.normW_permute {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ} {Q : ExtendedConfig N}
    (σ : Equiv.Perm (Fin N)) (hQ : IsExtendedSolution Γ Λ Q) :
    (Q.permute σ).normW = Q.normW := by
  rw [← (Q.permute σ).norm_vecW_eq_normW, ← (Q.permute σ).swapZW_vecZ,
    ((Q.permute σ).swapZW).norm_vecZ_eq_normZ, Q.permute_swapZW, hQ.swapZW.normZ_permute σ,
    ← Q.swapZW.norm_vecZ_eq_normZ, Q.swapZW_vecZ, Q.norm_vecW_eq_normW]

/-- Map an `ExtendedIndex N` along $\sigma^{-1}$ so that the maximal norm entry is preserved. -/
def unpermuteExtendedIndex {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ExtendedIndex N → ExtendedIndex N
  | Sum.inl i => Sum.inl (σ.symm i)
  | Sum.inr ⟨(j, k), hjk⟩ =>
    let a := σ.symm j
    let b := σ.symm k
    if h : a < b then
      Sum.inr ⟨(a, b), h⟩
    else
      Sum.inr ⟨(b, a), lt_of_le_of_ne (le_of_not_gt h) (σ.symm.injective.ne hjk.ne).symm⟩

theorem norm_vecZ_unpermuteExtendedIndex {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    {Q : ExtendedConfig N} (hQ : IsExtendedSolution Γ Λ Q) (σ : Equiv.Perm (Fin N))
    (idx : ExtendedIndex N) :
    ‖(Q.permute σ).vecZ (unpermuteExtendedIndex σ idx)‖ = ‖Q.vecZ idx‖ := by
  rcases idx with i | ⟨⟨j, k⟩, hjk⟩
  · simp [unpermuteExtendedIndex]
  · dsimp [unpermuteExtendedIndex]
    split_ifs with h
    · simp
    · simp [hQ.skew_Z k j]

/-- Permuting a `TwoColoredDiagram N` along $\sigma \in S_N$. -/
def TwoColoredDiagram.permute {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) : TwoColoredDiagram N where
  zStroke j k := D.zStroke (σ j) (σ k)
  wStroke j k := D.wStroke (σ j) (σ k)
  zCircle k := D.zCircle (σ k)
  wCircle k := D.wCircle (σ k)
  zStroke_symm j k := D.zStroke_symm (σ j) (σ k)
  zStroke_irrefl j := D.zStroke_irrefl (σ j)
  wStroke_symm j k := D.wStroke_symm (σ j) (σ k)
  wStroke_irrefl j := D.wStroke_irrefl (σ j)

@[simp]
theorem TwoColoredDiagram.permute_zStroke {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) (j k : Fin N) :
    (D.permute σ).zStroke j k = D.zStroke (σ j) (σ k) := rfl

@[simp]
theorem TwoColoredDiagram.permute_wStroke {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) (j k : Fin N) :
    (D.permute σ).wStroke j k = D.wStroke (σ j) (σ k) := rfl

@[simp]
theorem TwoColoredDiagram.permute_zCircle {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) (k : Fin N) :
    (D.permute σ).zCircle k = D.zCircle (σ k) := rfl

@[simp]
theorem TwoColoredDiagram.permute_wCircle {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) (k : Fin N) :
    (D.permute σ).wCircle k = D.wCircle (σ k) := rfl

theorem TwoColoredDiagram.permute_one {N : ℕ} (D : TwoColoredDiagram N) :
    D.permute 1 = D := by
  ext <;> rfl

theorem TwoColoredDiagram.permute_permute {N : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) :
    (D.permute σ₁).permute σ₂ = D.permute (σ₁ * σ₂) := by
  ext <;> rfl

theorem TwoColoredDiagram.permute_swapZW {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) :
    (D.permute σ).swapZW = D.swapZW.permute σ := by
  ext <;> rfl

theorem TwoColoredDiagram.swapZW_swapZW {N : ℕ} (D : TwoColoredDiagram N) :
    D.swapZW.swapZW = D := by
  ext <;> rfl

/-- Relabelling a `SingularSequence` along $\sigma \in S_N$ yields a `SingularSequence` for
$\Gamma \circ \sigma$ whose diagram is `S.diagram.permute σ`. -/
def SingularSequence.permute {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (σ : Equiv.Perm (Fin N)) (S : SingularSequence Γ Λ) : SingularSequence (Γ ∘ σ) Λ where
  seq n := (S.seq n).permute σ
  isMaxNorm n :=
    ⟨(S.sol n).permute σ, by
      rw [(S.sol n).normZ_permute σ, (S.sol n).normW_permute σ, S.normZ_eq_normW n]⟩
  normZ_pos n := by rw [(S.sol n).normZ_permute σ]; exact S.normZ_pos n
  tendsto_normZ := by
    have heq : (fun n ↦ ((S.seq n).permute σ).normZ) = fun n ↦ (S.seq n).normZ :=
      funext fun n ↦ (S.sol n).normZ_permute σ
    rw [heq]; exact S.tendsto_normZ
  maxIdxZ := unpermuteExtendedIndex σ S.maxIdxZ
  norm_maxIdxZ n := by
    rw [norm_vecZ_unpermuteExtendedIndex (S.sol n) σ S.maxIdxZ, (S.sol n).normZ_permute σ]
    exact S.norm_maxIdxZ n
  limZ
    | Sum.inl i => S.zLim (σ i)
    | Sum.inr ⟨(j, k), _⟩ => S.ZLim (σ j) (σ k)
  tendsto_unitZ := by
    rw [tendsto_pi_nhds]
    rintro (i | ⟨⟨j, k⟩, _⟩)
    · refine (S.tendsto_scaled_z (σ i)).congr fun n ↦ ?_
      change _ = (((S.seq n).permute σ).normZ)⁻¹ • ((S.seq n).permute σ).vecZ (Sum.inl i)
      rw [(S.sol n).normZ_permute σ, ExtendedConfig.vecZ_inl, ExtendedConfig.permute_z,
        Complex.real_smul, Complex.ofReal_inv, SingularSequence.invEpsSq_apply, div_eq_inv_mul]
    · refine (S.tendsto_scaled_Z (σ j) (σ k)).congr fun n ↦ ?_
      change _ = (((S.seq n).permute σ).normZ)⁻¹ • ((S.seq n).permute σ).vecZ (Sum.inr _)
      rw [(S.sol n).normZ_permute σ, ExtendedConfig.vecZ_inr, ExtendedConfig.permute_Z,
        Complex.real_smul, Complex.ofReal_inv, SingularSequence.invEpsSq_apply, div_eq_inv_mul]
  maxIdxW := unpermuteExtendedIndex σ S.maxIdxW
  norm_maxIdxW n := by
    have h := norm_vecZ_unpermuteExtendedIndex (S.sol n).swapZW σ S.maxIdxW
    rw [← ExtendedConfig.permute_swapZW, ExtendedConfig.swapZW_vecZ,
      ExtendedConfig.swapZW_vecZ] at h
    rw [h, (S.sol n).normW_permute σ]
    exact S.norm_maxIdxW n
  limW
    | Sum.inl i => S.wLim (σ i)
    | Sum.inr ⟨(j, k), _⟩ => S.WLim (σ j) (σ k)
  tendsto_unitW := by
    rw [tendsto_pi_nhds]
    rintro (i | ⟨⟨j, k⟩, _⟩)
    · refine (S.tendsto_scaled_w (σ i)).congr fun n ↦ ?_
      change _ = (((S.seq n).permute σ).normW)⁻¹ • ((S.seq n).permute σ).vecW (Sum.inl i)
      rw [(S.sol n).normW_permute σ, ← S.normZ_eq_normW n, ExtendedConfig.vecW_inl,
        ExtendedConfig.permute_w, Complex.real_smul, Complex.ofReal_inv,
        SingularSequence.invEpsSq_apply, div_eq_inv_mul]
    · refine (S.tendsto_scaled_W (σ j) (σ k)).congr fun n ↦ ?_
      change _ = (((S.seq n).permute σ).normW)⁻¹ • ((S.seq n).permute σ).vecW (Sum.inr _)
      rw [(S.sol n).normW_permute σ, ← S.normZ_eq_normW n, ExtendedConfig.vecW_inr,
        ExtendedConfig.permute_W, Complex.real_smul, Complex.ofReal_inv,
        SingularSequence.invEpsSq_apply, div_eq_inv_mul]

@[simp]
theorem SingularSequence.permute_diagram {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (σ : Equiv.Perm (Fin N)) (S : SingularSequence Γ Λ) :
    (S.permute σ).diagram = S.diagram.permute σ := by
  have hZ : ∀ j k : Fin N, (S.permute σ).ZLim j k = S.ZLim (σ j) (σ k) := fun j k ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [(S.permute σ).ZLim_of_lt hlt]; rfl
    · have h1 := CharZero.eq_neg_self_iff.mp ((S.permute σ).ZLim_skew j j)
      have h2 := CharZero.eq_neg_self_iff.mp (S.ZLim_skew (σ j) (σ j))
      rw [h1, h2]
    · rw [(S.permute σ).ZLim_skew j k, (S.permute σ).ZLim_of_lt hgt]
      change -S.ZLim (σ k) (σ j) = S.ZLim (σ j) (σ k)
      rw [S.ZLim_skew (σ k) (σ j), neg_neg]
  have hW : ∀ j k : Fin N, (S.permute σ).WLim j k = S.WLim (σ j) (σ k) := fun j k ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have h : (S.permute σ).swapZW.ZLim j k = (S.permute σ).limW (Sum.inr ⟨(j, k), hlt⟩) :=
        (S.permute σ).swapZW.ZLim_of_lt hlt
      exact h
    · have h1 := CharZero.eq_neg_self_iff.mp ((S.permute σ).swapZW.ZLim_skew j j)
      have h2 := CharZero.eq_neg_self_iff.mp (S.swapZW.ZLim_skew (σ j) (σ j))
      exact h1.trans h2.symm
    · have h1 := (S.permute σ).swapZW.ZLim_skew j k
      have h2 : (S.permute σ).swapZW.ZLim k j = S.WLim (σ k) (σ j) :=
        (S.permute σ).swapZW.ZLim_of_lt hgt
      have h3 := S.swapZW.ZLim_skew (σ k) (σ j)
      change (S.permute σ).WLim j k = -(S.permute σ).WLim k j at h1
      change (S.permute σ).WLim k j = S.WLim (σ k) (σ j) at h2
      change S.WLim (σ k) (σ j) = -S.WLim (σ j) (σ k) at h3
      rw [h1, h2, h3, neg_neg]
  ext j k
  · simp [SingularSequence.diagram_zStroke, hZ j k]
  · simp [SingularSequence.diagram_wStroke, hW j k]
  · rfl
  · rfl

/-! ### Symmetry Group Action $S_N \times \mathbb{Z}_2$ and `DiagramIso` -/

/-- Action of $(\sigma, \mathrm{swap}) \in S_N \times \mathbb{Z}_2$ on `TwoColoredDiagram N`. -/
def TwoColoredDiagram.act {N : ℕ} (σ : Equiv.Perm (Fin N)) (swap : Bool)
    (D : TwoColoredDiagram N) : TwoColoredDiagram N :=
  if swap then (D.permute σ).swapZW else D.permute σ

@[simp]
theorem TwoColoredDiagram.act_false {N : ℕ} (σ : Equiv.Perm (Fin N)) (D : TwoColoredDiagram N) :
    D.act σ false = D.permute σ := rfl

@[simp]
theorem TwoColoredDiagram.act_true {N : ℕ} (σ : Equiv.Perm (Fin N)) (D : TwoColoredDiagram N) :
    D.act σ true = (D.permute σ).swapZW := rfl

theorem TwoColoredDiagram.act_one_false {N : ℕ} (D : TwoColoredDiagram N) :
    D.act 1 false = D :=
  D.permute_one

theorem TwoColoredDiagram.act_act {N : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin N)) (b₁ b₂ : Bool)
    (D : TwoColoredDiagram N) :
    (D.act σ₁ b₁).act σ₂ b₂ = D.act (σ₁ * σ₂) (xor b₁ b₂) := by
  cases b₁ <;> cases b₂ <;>
    simp [TwoColoredDiagram.act, TwoColoredDiagram.permute_permute,
      TwoColoredDiagram.permute_swapZW, TwoColoredDiagram.swapZW_swapZW]

/-- Two diagrams on `N` vertices are isomorphic (`DiagramIso D₁ D₂`) if they lie in the same orbit
under vertex relabelling $S_N$ and color exchange $z \leftrightarrow w$ (Section 5, lines 773–790).
-/
def DiagramIso {N : ℕ} (D₁ D₂ : TwoColoredDiagram N) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (swap : Bool), D₁.act σ swap = D₂

theorem DiagramIso.refl {N : ℕ} (D : TwoColoredDiagram N) : DiagramIso D D :=
  ⟨1, false, D.act_one_false⟩

theorem DiagramIso.symm {N : ℕ} {D₁ D₂ : TwoColoredDiagram N} (h : DiagramIso D₁ D₂) :
    DiagramIso D₂ D₁ := by
  obtain ⟨σ, b, rfl⟩ := h
  refine ⟨σ.symm, b, ?_⟩
  rw [D₁.act_act]
  have hmul : σ * σ.symm = 1 := by ext x; simp
  have hxor : xor b b = false := by cases b <;> rfl
  rw [hmul, hxor, D₁.act_one_false]

theorem DiagramIso.trans {N : ℕ} {D₁ D₂ D₃ : TwoColoredDiagram N}
    (h12 : DiagramIso D₁ D₂) (h23 : DiagramIso D₂ D₃) : DiagramIso D₁ D₃ := by
  obtain ⟨σ₁, b₁, rfl⟩ := h12
  obtain ⟨σ₂, b₂, rfl⟩ := h23
  exact ⟨σ₁ * σ₂, xor b₁ b₂, (D₁.act_act σ₁ σ₂ b₁ b₂).symm⟩

theorem diagramIso_equivalence (N : ℕ) : Equivalence (@DiagramIso N) :=
  ⟨DiagramIso.refl, DiagramIso.symm, DiagramIso.trans⟩

/-- Realizability transfer under `DiagramIso`: if `S` is a singular sequence with nonzero real
vorticities and `DiagramIso S.diagram D'`, then `D'` is itself the diagram of a singular sequence
with nonzero real vorticities. -/
theorem SingularSequence.exists_of_diagramIso {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {D' : TwoColoredDiagram N}
    (hiso : DiagramIso S.diagram D') :
    ∃ (Γ' : Fin N → ℝ) (Λ' : ℂ) (S' : SingularSequence Γ' Λ'),
      (∀ i, Γ' i ≠ 0) ∧ S'.diagram = D' := by
  obtain ⟨σ, swap, rfl⟩ := hiso
  have hΓ' : ∀ i, (Γ ∘ σ) i ≠ 0 := fun i ↦ hΓ (σ i)
  cases swap
  · exact ⟨Γ ∘ σ, Λ, S.permute σ, hΓ', S.permute_diagram σ⟩
  · refine ⟨Γ ∘ σ, conj Λ, (S.permute σ).swapZW, hΓ', ?_⟩
    rw [SingularSequence.swapZW_diagram, S.permute_diagram σ]
    rfl

/-! ### Bicolored Vertices and Maximal Bicolored Stroke Count $C$ (Section 5, lines 780–785) -/

/-- Vertex `i` is a *bicolored vertex* if it is incident to at least one $z$-stroke and at least
one $w$-stroke (lines 780–781). -/
def TwoColoredDiagram.isBicoloredVertex {N : ℕ} (D : TwoColoredDiagram N) (i : Fin N) : Bool :=
  (List.finRange N).any (fun j ↦ D.zStroke i j) &&
    (List.finRange N).any (fun j ↦ D.wStroke i j)

/-- Total number of strokes ($z$-strokes plus $w$-strokes) emanating from vertex `i`. -/
def TwoColoredDiagram.vertexStrokeCount {N : ℕ} (D : TwoColoredDiagram N) (i : Fin N) : Nat :=
  (Finset.univ.filter (fun j ↦ D.zStroke i j = true)).card +
    (Finset.univ.filter (fun j ↦ D.wStroke i j = true)).card

/-- Number of strokes from `i` if `i` is a bicolored vertex, or `0` otherwise. -/
def TwoColoredDiagram.bicoloredVertexStrokes {N : ℕ} (D : TwoColoredDiagram N) (i : Fin N) : Nat :=
  if D.isBicoloredVertex i then D.vertexStrokeCount i else 0

/-- The Section 5 invariant $C$ (`maxBicoloredStrokes`): maximal number of strokes attached to a
bicolored vertex, or `0` when the diagram has no bicolored vertex (lines 782–784). -/
def TwoColoredDiagram.maxBicoloredStrokes {N : ℕ} (D : TwoColoredDiagram N) : Nat :=
  Finset.univ.sup D.bicoloredVertexStrokes

/-- As noted on lines 781–782, a bicolored vertex has at least $2$ strokes, so $C \neq 1$. -/
theorem TwoColoredDiagram.maxBicoloredStrokes_ne_one {N : ℕ} (D : TwoColoredDiagram N) :
    D.maxBicoloredStrokes ≠ 1 := by
  have hnot1 : ∀ i : Fin N, D.bicoloredVertexStrokes i ≠ 1 := by
    intro i
    dsimp [TwoColoredDiagram.bicoloredVertexStrokes]
    split_ifs with hbi
    · simp only [TwoColoredDiagram.isBicoloredVertex, Bool.and_eq_true, List.any_eq_true] at hbi
      obtain ⟨⟨j₁, _, hj₁⟩, ⟨j₂, _, hj₂⟩⟩ := hbi
      have h1 : 1 ≤ (Finset.univ.filter (fun j ↦ D.zStroke i j = true)).card :=
        Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
      have h2 : 1 ≤ (Finset.univ.filter (fun j ↦ D.wStroke i j = true)).card :=
        Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩⟩
      dsimp [TwoColoredDiagram.vertexStrokeCount]
      omega
    · decide
  intro heq
  by_cases hne : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i, _, hsup⟩ := Finset.exists_mem_eq_sup' hne D.bicoloredVertexStrokes
    rw [Finset.sup'_eq_sup] at hsup
    exact hnot1 i (hsup.symm.trans heq)
  · unfold TwoColoredDiagram.maxBicoloredStrokes at heq
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty] at heq
    exact Nat.noConfusion heq

theorem TwoColoredDiagram.maxBicoloredStrokes_swapZW {N : ℕ} (D : TwoColoredDiagram N) :
    D.swapZW.maxBicoloredStrokes = D.maxBicoloredStrokes := by
  have hbi : ∀ i, D.swapZW.isBicoloredVertex i = D.isBicoloredVertex i := fun i ↦
    Bool.and_comm _ _
  have hcnt : ∀ i, D.swapZW.vertexStrokeCount i = D.vertexStrokeCount i := fun i ↦
    Nat.add_comm _ _
  have hv : D.swapZW.bicoloredVertexStrokes = D.bicoloredVertexStrokes := by
    ext i; simp [TwoColoredDiagram.bicoloredVertexStrokes, hbi i, hcnt i]
  simp [TwoColoredDiagram.maxBicoloredStrokes, hv]

theorem TwoColoredDiagram.maxBicoloredStrokes_permute {N : ℕ} (σ : Equiv.Perm (Fin N))
    (D : TwoColoredDiagram N) :
    (D.permute σ).maxBicoloredStrokes = D.maxBicoloredStrokes := by
  have hbi : ∀ i, (D.permute σ).isBicoloredVertex i = D.isBicoloredVertex (σ i) := by
    intro i
    simp only [TwoColoredDiagram.isBicoloredVertex, TwoColoredDiagram.permute_zStroke,
      TwoColoredDiagram.permute_wStroke]
    congr 1 <;> {
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
    }
  have hcnt : ∀ i, (D.permute σ).vertexStrokeCount i = D.vertexStrokeCount (σ i) := by
    intro i
    have hcard : ∀ (f : Fin N → Fin N → Bool),
        (Finset.univ.filter (fun j ↦ f (σ i) (σ j) = true)).card =
          (Finset.univ.filter (fun k ↦ f (σ i) k = true)).card := fun f ↦
      Finset.card_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [σ.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2⟩, σ.apply_symm_apply k⟩)
    exact congrArg₂ HAdd.hAdd (hcard D.zStroke) (hcard D.wStroke)
  have hv : ∀ i, (D.permute σ).bicoloredVertexStrokes i = D.bicoloredVertexStrokes (σ i) := by
    intro i
    simp [TwoColoredDiagram.bicoloredVertexStrokes, hbi i, hcnt i]
  apply le_antisymm
  · exact Finset.sup_le fun i _ ↦ hv i ▸ Finset.le_sup (f := D.bicoloredVertexStrokes)
      (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun k _ ↦ by
      have h := Finset.le_sup (f := (D.permute σ).bicoloredVertexStrokes)
        (Finset.mem_univ (σ.symm k))
      rwa [hv (σ.symm k), σ.apply_symm_apply] at h

theorem DiagramIso.maxBicoloredStrokes_eq {N : ℕ} {D₁ D₂ : TwoColoredDiagram N}
    (h : DiagramIso D₁ D₂) :
    D₁.maxBicoloredStrokes = D₂.maxBicoloredStrokes := by
  obtain ⟨σ, swap, rfl⟩ := h
  cases swap
  · exact (D₁.maxBicoloredStrokes_permute σ).symm
  · dsimp [TwoColoredDiagram.act]
    rw [TwoColoredDiagram.maxBicoloredStrokes_swapZW, D₁.maxBicoloredStrokes_permute σ]

/-! ### Fast Bitmask-Backed Five-Vortex Admissibility Predicate (`AdmissibleFiveVortexDiagram`) -/

/-- Test whether vertex `i : Fin 5` belongs to the 5-bit subset mask `m : Nat`. -/
def inMask5 (m : Nat) (i : Fin 5) : Bool :=
  m.testBit i.val

/-- Convert a 5-bit subset mask `m : Nat` to `Finset (Fin 5)`. -/
def maskToFinset5 (m : Nat) : Finset (Fin 5) :=
  Finset.univ.filter (fun i ↦ inMask5 m i = true)

@[simp]
theorem mem_maskToFinset5 (m : Nat) (i : Fin 5) :
    i ∈ maskToFinset5 m ↔ inMask5 m i = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Cardinality of a 5-bit subset mask `m : Nat`. -/
def maskCard5 (m : Nat) : Nat :=
  ((List.finRange 5).filter (fun i ↦ inMask5 m i)).length

theorem card_maskToFinset5 (m : Nat) : (maskToFinset5 m).card = maskCard5 m := by
  have heq : maskToFinset5 m = ((List.finRange 5).filter (fun i ↦ inMask5 m i)).toFinset := by
    ext i
    simp
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  rfl

/-- Boolean test that `maskToFinset5 m` has no `stroke` edge to its complement in `Fin 5`. -/
def isIsolatedMask5 (stroke : Fin 5 → Fin 5 → Bool) (m : Nat) : Bool :=
  (List.finRange 5).all fun i ↦
    if inMask5 m i then
      (List.finRange 5).all fun j ↦ if inMask5 m j then true else !stroke i j
    else
      true

theorem isIsolatedZComponent_of_isIsolatedMask5 {D : TwoColoredDiagram 5} {m : Nat}
    (h : isIsolatedMask5 D.zStroke m = true) :
    D.IsIsolatedZComponent (maskToFinset5 m) := by
  intro i hi j hj
  simp only [mem_maskToFinset5] at hi hj
  simp only [isIsolatedMask5, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hi' := h i
  simp only [hi, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hi'
  have hj' := hi' j
  have hjm : inMask5 m j = false := Bool.eq_false_iff.mpr hj
  simpa [hjm] using hj'

/-- Boolean test that every distinct pair in `maskToFinset5 m` has `stroke i j = true`. -/
def isFullMask5 (stroke : Fin 5 → Fin 5 → Bool) (m : Nat) : Bool :=
  (List.finRange 5).all fun i ↦
    if inMask5 m i then
      (List.finRange 5).all fun j ↦
        if inMask5 m j && decide (i ≠ j) then stroke i j else true
    else
      true

theorem fullStroke_of_isFullMask5 {stroke : Fin 5 → Fin 5 → Bool} {m : Nat}
    (h : isFullMask5 stroke m = true) :
    ∀ i ∈ maskToFinset5 m, ∀ j ∈ maskToFinset5 m, i ≠ j → stroke i j = true := by
  intro i hi j hj hij
  simp only [mem_maskToFinset5] at hi hj
  simp only [isFullMask5, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hi' := h i
  simp only [hi, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hi'
  simpa [hj, hij] using hi' j

/-- Single-color basic diagram rules (Rules I, II, IV.1, VI) on `D : TwoColoredDiagram 5`. -/
def BasicOneColorRules5 (D : TwoColoredDiagram 5) : Bool :=
  -- Rule I.3: at least one z-stroke exists
  ((List.finRange 5).any fun i ↦ (List.finRange 5).any fun j ↦ D.zStroke i j) &&
  -- Rule VI: zStroke is transitive on distinct triples
  ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦ (List.finRange 5).all fun k ↦
    if decide (i ≠ k) && D.zStroke i j && D.zStroke j k then D.zStroke i k else true) &&
  -- Rule I.1 & I.2: circle has stroke, degree-1 vertex is circled
  ((List.finRange 5).all fun i ↦
    let nbrs := (List.finRange 5).filter (fun j ↦ D.zStroke i j)
    (!D.zCircle i || decide (0 < nbrs.length)) &&
      (!decide (nbrs.length = 1) || D.zCircle i)) &&
  -- Rule II: w-stroke preserves z-circles
  ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
    if D.wStroke i j then D.zCircle i == D.zCircle j else true) &&
  -- Rule IV.1: no isolated z-component has exactly 1 z-circled vertex
  ((List.finRange 32).all fun m ↦
    if isIsolatedMask5 D.zStroke m.val then
      let cCnt := ((List.finRange 5).filter (fun i ↦ inMask5 m.val i && D.zCircle i)).length
      decide (cCnt ≠ 1)
    else
      true)

theorem BasicOneColorRules5_def (D : TwoColoredDiagram 5) :
    BasicOneColorRules5 D =
      (((List.finRange 5).any fun i ↦ (List.finRange 5).any fun j ↦ D.zStroke i j) &&
      ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦ (List.finRange 5).all fun k ↦
        if decide (i ≠ k) && D.zStroke i j && D.zStroke j k then D.zStroke i k else true) &&
      ((List.finRange 5).all fun i ↦
        let nbrs := (List.finRange 5).filter (fun j ↦ D.zStroke i j)
        (!D.zCircle i || decide (0 < nbrs.length)) &&
          (!decide (nbrs.length = 1) || D.zCircle i)) &&
      ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
        if D.wStroke i j then D.zCircle i == D.zCircle j else true) &&
      ((List.finRange 32).all fun m ↦
        if isIsolatedMask5 D.zStroke m.val then
          let cCnt := ((List.finRange 5).filter (fun i ↦ inMask5 m.val i && D.zCircle i)).length
          decide (cCnt ≠ 1)
        else
          true)) := rfl

/-- Combined basic rules (Rules I, II, IV.1, VI) in both colors. -/
def BasicDiagramRules5 (D : TwoColoredDiagram 5) : Bool :=
  BasicOneColorRules5 D && BasicOneColorRules5 D.swapZW

/-- Boolean test that `maskToFinset5 c` is forced to have $\sum_{k \in C} \Gamma_k = 0$ by Rule IV.2
in the $z$-diagram of `D`. -/
def forcesZeroVorticityOne5 (D : TwoColoredDiagram 5) (c : Nat) : Bool :=
  decide (2 ≤ maskCard5 c) &&
    isFullMask5 D.wStroke c &&
    (List.finRange 32).any fun m ↦
      isIsolatedMask5 D.zStroke m.val &&
        (List.finRange 5).all fun i ↦ (inMask5 m.val i && D.zCircle i) == inMask5 c i

/-- Combined zero-vorticity certificate in either color. -/
def forcesZeroVorticity5 (D : TwoColoredDiagram 5) (c : Nat) : Bool :=
  forcesZeroVorticityOne5 D c || forcesZeroVorticityOne5 D.swapZW c

/-- Boolean test that `maskToFinset5 k` is forced to have $L_K = 0$ by Proposition 4.3 (`prp_LI`) in
the $z$-diagram of `D`. -/
def forcesZeroAngMomOne5 (D : TwoColoredDiagram 5) (k : Nat) : Bool :=
  decide (3 ≤ maskCard5 k) &&
    isIsolatedMask5 D.zStroke k &&
    isFullMask5 D.zStroke k &&
    (List.finRange 5).all fun i ↦ if inMask5 k i then !D.zCircle i else true

/-- Combined zero-angular-momentum certificate in either color. -/
def forcesZeroAngMom5 (D : TwoColoredDiagram 5) (k : Nat) : Bool :=
  forcesZeroAngMomOne5 D k || forcesZeroAngMomOne5 D.swapZW k

/-- Section 4 exclusions oriented with primary color $z$ on `D₁` (with `D₀` providing the symmetric
zero-vorticity certificates). -/
def Section4OneColorRules5 (D₀ D₁ : TwoColoredDiagram 5) : Bool :=
  -- Exclusion B: pair {u, v} with Γ_u + Γ_v = 0
  ((List.finRange 5).all fun u ↦ (List.finRange 5).all fun v ↦
    if decide (u < v) && D₁.zCircle u && D₁.zCircle v then
      let hasZeroPair := (List.finRange 32).any fun c ↦
        forcesZeroVorticity5 D₀ c.val &&
          (List.finRange 5).all fun i ↦
            inMask5 c.val i == (decide (i = u) || decide (i = v))
      if hasZeroPair then
        -- B.1: Prop 4.1 / Cor 4.2 when {u, v} are the only z-circles and have a z- or w-stroke
        (!(D₁.zStroke u v || D₁.wStroke u v) ||
          !(List.finRange 5).all fun j ↦
            if decide (j ≠ u) && decide (j ≠ v) then !D₁.zCircle j else true) &&
        -- B.2: Uncircled-apex isolated z-triangle {u, v, d}
        ((List.finRange 5).all fun d ↦
          if decide (d ≠ u) && decide (d ≠ v) && !D₁.zCircle d &&
              (D₁.zStroke u d || D₁.zStroke v d) then
            !(List.finRange 5).all fun j ↦
              if j = u || j = v || j = d then
                (List.finRange 5).all fun k ↦
                  if k = u || k = v || k = d then true else !D₁.zStroke j k
              else
                true
          else
            true)
      else
        true
    else
      true) &&
  -- Exclusion C: Props 4.7 & 4.10 (isolated fully-stroked z-circled K of size 3 or 4, rest
  -- uncircled)
  ((List.finRange 32).all fun m ↦
    let sz := maskCard5 m.val
    if decide (sz = 3 ∨ sz = 4) &&
        isIsolatedMask5 D₁.zStroke m.val &&
        isFullMask5 D₁.zStroke m.val &&
        isFullMask5 D₁.wStroke m.val then
      !((List.finRange 5).all fun i ↦ D₁.zCircle i == inMask5 m.val i)
    else
      true) &&
  -- Exclusion D: Prop 4.9 (two disjoint z-isolated zw-edges of z-circled vertices on Fin 5)
  ((List.finRange 5).all fun u ↦ (List.finRange 5).all fun v ↦
    if decide (u < v) && D₁.isZWEdge u v && D₁.zCircle u && D₁.zCircle v &&
        ((List.finRange 5).all fun k ↦
          if k = u || k = v then true else !D₁.zStroke u k && !D₁.zStroke v k) then
      (List.finRange 5).all fun p ↦ (List.finRange 5).all fun q ↦
        if decide (p < q) && decide (u < p) && decide (v ≠ p) && decide (v ≠ q) &&
            D₁.isZWEdge p q && D₁.zCircle p && D₁.zCircle q then
          !((List.finRange 5).all fun k ↦
            if k = p || k = q then true else !D₁.zStroke p k && !D₁.zStroke q k)
        else
          true
    else
      true)

/-- Combined Section 4 exclusions on `D : TwoColoredDiagram 5` (Corollary 4.4 + both orientations of
`Section4OneColorRules5`). -/
def Section4Rules5 (D : TwoColoredDiagram 5) : Bool :=
  -- Exclusion A: Corollary 4.4 parts (1)–(3) on zero-angular-momentum subsets
  ((List.finRange 32).all fun k ↦
    if forcesZeroAngMom5 D k.val then
      !forcesZeroVorticity5 D k.val &&
      ((List.finRange 5).all fun u ↦
        if inMask5 k.val u then
          !(List.finRange 32).any fun c ↦
            forcesZeroVorticity5 D c.val &&
              (List.finRange 5).all fun i ↦
                inMask5 c.val i == (inMask5 k.val i && decide (i ≠ u))
        else
          !(List.finRange 32).any fun k2 ↦
            forcesZeroAngMom5 D k2.val &&
              (List.finRange 5).all fun i ↦
                inMask5 k2.val i == (inMask5 k.val i || decide (i = u)))
    else
      true) &&
  Section4OneColorRules5 D D &&
  Section4OneColorRules5 D D.swapZW

/-- Master decidable admissibility predicate for two-colored diagrams of the planar five-vortex
problem (Sections 3–5). -/
def AdmissibleFiveVortexDiagram (D : TwoColoredDiagram 5) : Bool :=
  BasicDiagramRules5 D && Section4Rules5 D

/-! ### Analytical Soundness of `AdmissibleFiveVortexDiagram` -/

private theorem forcesZeroVorticityOne5_sound {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {c : Nat}
    (hc : forcesZeroVorticityOne5 S.diagram c = true) :
    subsetVorticity Γ (maskToFinset5 c) = 0 := by
  simp only [forcesZeroVorticityOne5, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and, List.all_eq_true, true_implies, beq_iff_eq] at hc
  obtain ⟨⟨hcard2, hfullW⟩, ⟨m, hisoM, hfilt⟩⟩ := hc
  have hiso : S.diagram.IsIsolatedZComponent (maskToFinset5 m.val) :=
    isIsolatedZComponent_of_isIsolatedMask5 hisoM
  have hfilt_eq : (maskToFinset5 m.val).filter (fun i ↦ S.diagram.zCircle i = true) =
      maskToFinset5 c := by
    ext i
    simp only [Finset.mem_filter, mem_maskToFinset5, ← Bool.and_eq_true, hfilt i]
  have hCne : (maskToFinset5 c).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_maskToFinset5]
    omega
  have hrule4 := (S.rule_IV hΓ hiso).2
  rw [hfilt_eq] at hrule4
  refine hrule4 hCne fun i hi j hj ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [S.isZClose_iff_zLim_eq]
  · exact S.isZClose_of_wStroke (fullStroke_of_isFullMask5 hfullW i hi j hj hij)

private theorem forcesZeroVorticity5_sound {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {c : Nat}
    (hc : forcesZeroVorticity5 S.diagram c = true) :
    subsetVorticity Γ (maskToFinset5 c) = 0 := by
  simp only [forcesZeroVorticity5, Bool.or_eq_true] at hc
  rcases hc with h1 | h2
  · exact forcesZeroVorticityOne5_sound S hΓ h1
  · exact forcesZeroVorticityOne5_sound S.swapZW hΓ h2

private theorem forcesZeroAngMomOne5_sound {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k : Nat}
    (hk : forcesZeroAngMomOne5 S.diagram k = true) :
    3 ≤ (maskToFinset5 k).card ∧ subsetAngularMomentum Γ (maskToFinset5 k) = 0 := by
  simp only [forcesZeroAngMomOne5, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hk
  obtain ⟨⟨⟨hcard3, hisoK⟩, hfullK⟩, huncirc⟩ := hk
  have hcard : 3 ≤ (maskToFinset5 k).card := by rw [card_maskToFinset5]; exact hcard3
  have hKne : (maskToFinset5 k).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hcard, S.prp_LI hKne (isIsolatedZComponent_of_isIsolatedMask5 hisoK)
    (fullStroke_of_isFullMask5 hfullK) (fun i hi ↦ ?_)⟩
  have him : inMask5 k i = true := (mem_maskToFinset5 k i).mp hi
  simpa [him] using huncirc i

private theorem forcesZeroAngMom5_sound {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k : Nat}
    (hk : forcesZeroAngMom5 S.diagram k = true) :
    3 ≤ (maskToFinset5 k).card ∧ subsetAngularMomentum Γ (maskToFinset5 k) = 0 := by
  simp only [forcesZeroAngMom5, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact forcesZeroAngMomOne5_sound S h1
  · exact forcesZeroAngMomOne5_sound S.swapZW h2

private theorem basicOneColorRules5_sound {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) :
    BasicOneColorRules5 S.diagram = true := by
  simp only [BasicOneColorRules5, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- Rule I.3
    obtain ⟨j, k, _, hst⟩ := S.rule_I_exists_stroke
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    exact ⟨j, k, hst⟩
  · -- Rule VI
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j k
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      exact S.rule_VI h.1.1 h.1.2 h.2
    · rfl
  · -- Rule I.1 & I.2
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true]
    intro i
    constructor
    · by_cases hci : S.diagram.zCircle i = true
      · obtain ⟨j, _, hst⟩ := S.rule_I_circle_has_stroke hci
        have hmem : j ∈ (List.finRange 5).filter (fun k ↦ S.diagram.zStroke i k) :=
          List.mem_filter.mpr ⟨List.mem_finRange j, S.diagram.zStroke_symm j i ▸ hst⟩
        have hpos : 0 < ((List.finRange 5).filter (fun k ↦ S.diagram.zStroke i k)).length :=
          List.length_pos_of_mem hmem
        rw [hci]
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact hpos
      · rw [Bool.eq_false_iff.mpr hci]
        rfl
    · by_cases hlen : ((List.finRange 5).filter (fun k ↦ S.diagram.zStroke i k)).length = 1
      · obtain ⟨j, hj_eq⟩ := List.length_eq_one_iff.mp hlen
        have hj_mem : j ∈ (List.finRange 5).filter (fun k ↦ S.diagram.zStroke i k) := by
          rw [hj_eq]; exact List.mem_singleton.mpr rfl
        have hst : S.diagram.zStroke i j = true := (List.mem_filter.mp hj_mem).2
        have hnone : ∀ m : Fin 5, m ≠ i → m ≠ j → S.diagram.zStroke i m = false := by
          intro m _ hmj
          by_contra hnot
          have hm_mem : m ∈ (List.finRange 5).filter (fun k ↦ S.diagram.zStroke i k) :=
            List.mem_filter.mpr ⟨List.mem_finRange m, Bool.eq_true_of_not_eq_false hnot⟩
          rw [hj_eq, List.mem_singleton] at hm_mem
          exact hmj hm_mem
        have hc : S.diagram.zCircle i = true := by
          rcases S.rule_I_stroke_end hΓ (S.diagram.zStroke_symm i j ▸ hst) with
            hc | ⟨m, hmi, hmj, hmi_st⟩
          · exact hc
          · have him_st : S.diagram.zStroke i m = true := S.diagram.zStroke_symm m i ▸ hmi_st
            rw [hnone m hmi hmj] at him_st
            exact Bool.noConfusion him_st
        rw [hc, Bool.or_true]
      · simp only [hlen, decide_false, Bool.not_false, Bool.true_or]
  · -- Rule II
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j
    split_ifs with hw
    · exact beq_iff_eq.mpr (S.rule_II (S.isZClose_of_wStroke hw))
    · rfl
  · -- Rule IV.1
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro m
    split_ifs with hisoM
    · simp only [decide_eq_true_eq]
      have hiso := isIsolatedZComponent_of_isIsolatedMask5 hisoM
      have hcard_eq : ((List.finRange 5).filter
            (fun i ↦ inMask5 m.val i && S.diagram.zCircle i)).length =
          ((maskToFinset5 m.val).filter (fun i ↦ S.diagram.zCircle i = true)).card := by
        have hset : (maskToFinset5 m.val).filter (fun i ↦ S.diagram.zCircle i = true) =
            ((List.finRange 5).filter
              (fun i ↦ inMask5 m.val i && S.diagram.zCircle i)).toFinset := by
          ext i
          simp [Bool.and_eq_true]
        rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      rw [hcard_eq]
      intro hcard1
      obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hk₀_mem : k₀ ∈ (maskToFinset5 m.val).filter (fun i ↦ S.diagram.zCircle i = true) := by
        rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
      obtain ⟨hk₀_m, hck₀⟩ := Finset.mem_filter.mp hk₀_mem
      obtain ⟨k₁, hk₁_m, hne, hck₁⟩ := (S.rule_IV hΓ hiso).1 k₀ hk₀_m hck₀
      have hk₁_mem : k₁ ∈ (maskToFinset5 m.val).filter (fun i ↦ S.diagram.zCircle i = true) :=
        Finset.mem_filter.mpr ⟨hk₁_m, hck₁⟩
      rw [hk₀_eq, Finset.mem_singleton] at hk₁_mem
      exact hne hk₁_mem
    · rfl

private theorem section4OneColorRules5_sound {Γ : Fin 5 → ℝ} {Λ₀ Λ₁ : ℂ}
    (S₀ : SingularSequence Γ Λ₀) (S₁ : SingularSequence Γ Λ₁) (hΓ : ∀ i, Γ i ≠ 0) :
    Section4OneColorRules5 S₀.diagram S₁.diagram = true := by
  simp only [Section4OneColorRules5, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Exclusion B
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro u v
    split_ifs with huv_c hzpair
    · simp only [decide_eq_true_eq] at huv_c
      obtain ⟨⟨huv_lt, hcu⟩, hcv⟩ := huv_c
      have huv : u ≠ v := huv_lt.ne
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        List.all_eq_true, true_implies, beq_iff_eq] at hzpair
      obtain ⟨c, hzv_c, hc_mem⟩ := hzpair
      have hpair_eq : maskToFinset5 c.val = {u, v} := by
        ext i; simp [hc_mem i]
      have hsum0 : Γ u + Γ v = 0 := by
        have h0 := forcesZeroVorticity5_sound S₀ hΓ hzv_c
        rwa [hpair_eq, subsetVorticity_apply, Finset.sum_pair huv] at h0
      rw [Bool.and_eq_true]
      constructor
      · -- B.1: Prop 4.1 / Cor 4.2
        by_contra hbad
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
        obtain ⟨hst_or, honly_all⟩ := hbad
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at honly_all
        have honly : ∀ j : Fin 5, j ≠ u → j ≠ v → S₁.diagram.zCircle j = false := by
          intro j hju hjv
          simpa [hju, hjv] using honly_all j
        rcases Bool.or_eq_true_iff.mp hst_or with hstZ | hstW
        · exact (S₁.cor_sumT12_only_two huv hcu hcv honly hstZ (hΓ u)).2.1 hsum0
        · have hcl : S₁.IsZClose u v := S₁.isZClose_of_wStroke hstW
          have hnot_other : ∀ j : Fin 5, j ≠ u → j ≠ v → ¬ S₁.IsZClose u j := by
            intro j hju hjv hclj
            have heq := S₁.rule_II hclj
            rw [hcu, honly j hju hjv] at heq
            exact Bool.noConfusion heq
          exact (S₁.prp_sumT12 huv hcu hcv hcl hnot_other).1 hsum0
      · -- B.2: Uncircled-apex isolated z-triangle {u, v, d}
        simp only [List.all_eq_true, List.mem_finRange, true_implies]
        intro d
        split_ifs with hd_cond
        · simp only [decide_eq_true_eq, Bool.not_eq_true'] at hd_cond
          obtain ⟨⟨⟨hdu, hdv⟩, hcd⟩, hst_d⟩ := hd_cond
          rw [Bool.not_eq_true']
          by_contra hnot_f
          have hiso_b := Bool.eq_true_of_not_eq_false hnot_f
          simp only [List.all_eq_true, List.mem_finRange, true_implies] at hiso_b
          have hiso_tri : S₁.diagram.IsIsolatedZComponent ({u, v, d} : Finset (Fin 5)) := by
            intro j hj k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
            have hj_b : (decide (j = u) || decide (j = v) || decide (j = d)) = true := by
              rcases hj with rfl | rfl | rfl <;> simp
            have hj' := hiso_b j
            simp only [hj_b, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hj'
            have hku : k ≠ u := fun h ↦ hk (Or.inl h)
            have hkv : k ≠ v := fun h ↦ hk (Or.inr (Or.inl h))
            have hkd : k ≠ d := fun h ↦ hk (Or.inr (Or.inr h))
            simpa [hku, hkv, hkd] using hj' k
          rcases Bool.or_eq_true_iff.mp hst_d with hud | hvd
          · exact S₁.isolated_zTriangle_two_circles_sum_ne_zero hΓ huv hdu.symm hdv.symm
              hud hiso_tri hcu hcv hcd hsum0
          · have hiso_swap : S₁.diagram.IsIsolatedZComponent ({v, u, d} : Finset (Fin 5)) := by
              convert hiso_tri using 1
              ext x; simp [or_left_comm]
            have hsum_vu : Γ v + Γ u = 0 := add_comm (Γ u) (Γ v) ▸ hsum0
            exact S₁.isolated_zTriangle_two_circles_sum_ne_zero hΓ huv.symm hdv.symm hdu.symm
              hvd hiso_swap hcv hcu hcd hsum_vu
        · rfl
    · rfl
    · rfl
  · -- Exclusion C: Props 4.7 & 4.10
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro m
    split_ifs with hm
    · simp only [decide_eq_true_eq] at hm
      obtain ⟨⟨⟨hsz, hisoM⟩, hfullZ⟩, hfullW⟩ := hm
      rw [Bool.not_eq_true']
      by_contra hnot_f
      have hcirc_all := Bool.eq_true_of_not_eq_false hnot_f
      simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hcirc_all
      have hKne : (maskToFinset5 m.val).Nonempty := by
        apply Finset.card_pos.mp
        rw [card_maskToFinset5]
        rcases hsz with h3 | h4 <;> omega
      obtain ⟨i₀, hi₀⟩ := hKne
      have hnot := S₁.not_forall_constOne_prec_of_isolated_fullyStroked hΓ hi₀
        (isIsolatedZComponent_of_isIsolatedMask5 hisoM)
        (fullStroke_of_isFullMask5 hfullZ)
        (fullStroke_of_isFullMask5 hfullW)
        (fun k hk ↦ (hcirc_all k).trans (mem_maskToFinset5 m.val k |>.mp hk))
      apply hnot
      intro k hk
      have hck : S₁.diagram.zCircle k = false :=
        (hcirc_all k).trans (Bool.eq_false_iff.mpr (mt (mem_maskToFinset5 m.val k).mpr hk))
      have hci₀ : S₁.diagram.zCircle i₀ = true :=
        (hcirc_all i₀).trans (mem_maskToFinset5 m.val i₀ |>.mp hi₀)
      have hnot_cl : ¬ S₁.IsZClose k i₀ := by
        intro hcl
        have heq := S₁.rule_II hcl
        rw [hck, hci₀] at heq
        exact Bool.noConfusion heq
      exact S₁.constOne_asympPrec_zDiff_of_not_isZClose hnot_cl
    · rfl
  · -- Exclusion D: Prop 4.9 on Fin 5
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro u v
    split_ifs with huv_cond
    · simp only [decide_eq_true_eq] at huv_cond
      obtain ⟨⟨⟨⟨huv_lt, hzw_uv⟩, hcu⟩, hcv⟩, hiso_uv_b⟩ := huv_cond
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      intro p q
      split_ifs with hpq_cond
      · simp only [decide_eq_true_eq] at hpq_cond
        obtain ⟨⟨⟨⟨⟨⟨hpq_lt, hup_lt⟩, hvp⟩, hvq⟩, hzw_pq⟩, hcp⟩, hcq⟩ := hpq_cond
        rw [Bool.not_eq_true']
        by_contra hnot_f
        have hiso_pq_b := Bool.eq_true_of_not_eq_false hnot_f
        simp only [List.all_eq_true, List.mem_finRange, true_implies] at hiso_pq_b
        have hiso_uv : S₁.diagram.IsIsolatedZComponent ({u, v} : Finset (Fin 5)) := by
          intro j hj k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
          obtain ⟨hku, hkv⟩ := not_or.mp hk
          have hk' : S₁.diagram.zStroke u k = false ∧ S₁.diagram.zStroke v k = false := by
            simpa [hku, hkv] using hiso_uv_b k
          rcases hj with rfl | rfl
          · exact hk'.1
          · exact hk'.2
        have hiso_pq : S₁.diagram.IsIsolatedZComponent ({p, q} : Finset (Fin 5)) := by
          intro j hj k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
          obtain ⟨hkp, hkq⟩ := not_or.mp hk
          have hk' : S₁.diagram.zStroke p k = false ∧ S₁.diagram.zStroke q k = false := by
            simpa [hkp, hkq] using hiso_pq_b k
          rcases hj with rfl | rfl
          · exact hk'.1
          · exact hk'.2
        exact False.elim (S₁.prp_dumbbell_five_false hΓ huv_lt.ne hpq_lt.ne hup_lt.ne
          (lt_trans hup_lt hpq_lt).ne hvp hvq hzw_uv hzw_pq hcu hcv hcp hcq hiso_uv hiso_pq)
      · rfl
    · rfl

/-- **Analytical Soundness Theorem for Five-Vortex Diagrams**: For every singular sequence `S` of
the planar five-vortex problem with nonzero real vorticities ($\forall i, \Gamma_i \neq 0$), the
associated two-colored diagram satisfies `AdmissibleFiveVortexDiagram S.diagram = true`. -/
theorem SingularSequence.admissible_five_vortex_diagram {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) :
    AdmissibleFiveVortexDiagram S.diagram = true := by
  simp only [AdmissibleFiveVortexDiagram, BasicDiagramRules5, Section4Rules5, Bool.and_eq_true]
  refine ⟨⟨basicOneColorRules5_sound S hΓ, ?_⟩, ⟨⟨?_, section4OneColorRules5_sound S S hΓ⟩, ?_⟩⟩
  · simpa using basicOneColorRules5_sound S.swapZW hΓ
  · -- Exclusion A: Corollary 4.4 parts (1)–(3)
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro k
    split_ifs with hk
    · obtain ⟨hcard3, hLK⟩ := forcesZeroAngMom5_sound S hk
      have hKne : (maskToFinset5 k.val).Nonempty := Finset.card_pos.mp (by omega)
      simp only [Bool.and_eq_true]
      constructor
      · rw [Bool.not_eq_true']
        by_contra hnot_f
        have hvK := forcesZeroVorticity5_sound S hΓ (Bool.eq_true_of_not_eq_false hnot_f)
        exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
          hKne (fun j _ ↦ hΓ j) ⟨hvK, hLK⟩
      · simp only [List.all_eq_true, List.mem_finRange, true_implies]
        intro u
        split_ifs with hu
        · rw [Bool.not_eq_true']
          by_contra hnot_f
          have hex := Bool.eq_true_of_not_eq_false hnot_f
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
            List.all_eq_true, true_implies, beq_iff_eq] at hex
          obtain ⟨c, hzv_c, hc_mem⟩ := hex
          have hv_c := forcesZeroVorticity5_sound S hΓ hzv_c
          have hc_eq : maskToFinset5 c.val = (maskToFinset5 k.val).erase u := by
            ext i
            simp only [mem_maskToFinset5, Finset.mem_erase, hc_mem i, Bool.and_eq_true,
              decide_eq_true_eq, and_comm]
          have hu_mem : u ∈ maskToFinset5 k.val := (mem_maskToFinset5 k.val u).mpr hu
          have hins : maskToFinset5 k.val = insert u (maskToFinset5 c.val) := by
            rw [hc_eq, Finset.insert_erase hu_mem]
          have hu_not : u ∉ maskToFinset5 c.val := by rw [hc_eq]; exact Finset.notMem_erase u _
          have hsplit := subsetAngularMomentum_insert Γ hu_not
          rw [← hins, hLK, hv_c, mul_zero, add_zero] at hsplit
          have hCne : (maskToFinset5 c.val).Nonempty := by
            apply Finset.card_pos.mp
            rw [hc_eq, Finset.card_erase_of_mem hu_mem]
            omega
          exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
            hCne (fun j _ ↦ hΓ j) ⟨hv_c, hsplit.symm⟩
        · rw [Bool.not_eq_true']
          by_contra hnot_f
          have hex := Bool.eq_true_of_not_eq_false hnot_f
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
            List.all_eq_true, true_implies, beq_iff_eq] at hex
          obtain ⟨k2, hzL2, hk2_mem⟩ := hex
          obtain ⟨_, hLK2⟩ := forcesZeroAngMom5_sound S hzL2
          have hk2_eq : maskToFinset5 k2.val = insert u (maskToFinset5 k.val) := by
            ext i
            simp only [mem_maskToFinset5, Finset.mem_insert, hk2_mem i, Bool.or_eq_true,
              decide_eq_true_eq, or_comm]
          have hu_not : u ∉ maskToFinset5 k.val := by
            rw [mem_maskToFinset5]; exact fun h ↦ hu h
          rw [hk2_eq, subsetAngularMomentum_insert Γ hu_not, hLK, zero_add] at hLK2
          have hvK : subsetVorticity Γ (maskToFinset5 k.val) = 0 :=
            (mul_eq_zero.mp hLK2).resolve_left (hΓ u)
          exact not_subsetVorticity_eq_zero_and_subsetAngularMomentum_eq_zero
            hKne (fun j _ ↦ hΓ j) ⟨hvK, hLK⟩
    · rfl
  · simpa using section4OneColorRules5_sound S S.swapZW hΓ

/-- Every diagram isomorphic to `S.diagram` (for a non-degenerate five-vortex singular sequence)
satisfies `AdmissibleFiveVortexDiagram D = true`. -/
theorem SingularSequence.admissible_of_diagramIso {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {D : TwoColoredDiagram 5}
    (hiso : DiagramIso S.diagram D) :
    AdmissibleFiveVortexDiagram D = true := by
  obtain ⟨Γ', Λ', S', hΓ', rfl⟩ := S.exists_of_diagramIso hΓ hiso
  exact S'.admissible_five_vortex_diagram hΓ'

end Papers.arxiv_2411_09715
