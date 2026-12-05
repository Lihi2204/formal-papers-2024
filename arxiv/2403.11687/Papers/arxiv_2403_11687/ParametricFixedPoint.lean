module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2403_11687.ConservativeDeriv

/-!
# Parametric Nonsmooth Fixed-Point Mappings and Implicit Conservative Derivatives

Formalizes Assumption `ass:lipsel`, the parametric contraction fixed-point solution $w(\lambda)$,
the implicit and fixed-point conservative derivatives $\D{w}^{\imp}(\lambda)$ \eqref{eq:Jimp} and
$\D{w}^{\fix}(\lambda)$ \eqref{eq:Jfix}, their inclusion and path differentiability, the global
piecewise Lipschitz excess bound at $w(\lambda)$ (`lm:glolipphi`), finite-sum conservative
derivative preservation (`rm:sumphi`), and the sup-norm bounds (`lm:Jimpfixbound`) for
`arXiv:2403.11687v1` (Section 3 and Appendix B).

## Main declarations

- `Papers.arxiv_2403_11687.AssLipsel`: parametric piecewise $L$-Lipschitz smooth definable
  contraction assumptions (Assumption `ass:lipsel`).
- `Papers.arxiv_2403_11687.AssLipsel.DPhi`, `Papers.arxiv_2403_11687.AssLipsel.DPhi₁`,
  `Papers.arxiv_2403_11687.AssLipsel.DPhi₂`: selection conservative derivative $\D{\Phi}$ and its
  block projections $\D{\Phi,1}$ and $\D{\Phi,2}$.
- `Papers.arxiv_2403_11687.AssLipsel.fixedPointSol`,
  `Papers.arxiv_2403_11687.AssLipsel.fixedPointSol_eq`,
  `Papers.arxiv_2403_11687.AssLipsel.existsUnique_fixedPointSol`: unique fixed point
  $w(\lambda)$ of $u \mapsto \Phi(u, \lambda)$ for $\lambda \in O_\Lambda$.
- `Papers.arxiv_2403_11687.AssLipsel.impConservativeDeriv`,
  `Papers.arxiv_2403_11687.AssLipsel.fixConservativeDeriv`,
  `Papers.arxiv_2403_11687.AssLipsel.impConservativeDeriv_subset_fixConservativeDeriv`: implicit
  and fixed-point conservative derivatives \eqref{eq:Jimp}--\eqref{eq:Jfix} and their inclusion.
- `Papers.arxiv_2403_11687.AssLipsel.isConservativeDeriv_fixConservativeDeriv`,
  `Papers.arxiv_2403_11687.AssLipsel.isConservativeDeriv_impConservativeDeriv`: path
  differentiability of $w$ on $O_\Lambda$ with respect to both $\D{w}^{\fix}$ and $\D{w}^{\imp}$.
- `Papers.arxiv_2403_11687.AssLipsel.glolip_fixedPoint`: Lemma `lm:glolipphi`.
- `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_inv_one_sub_le`,
  `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_impConservativeDeriv_le_fix`,
  `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_fixConservativeDeriv_le`: Lemma `lm:Jimpfixbound`.
- `Papers.arxiv_2403_11687.sumSelection_isConservativeDeriv_and_glolip`: Remark `rm:sumphi`.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Assumption `ass:lipsel` (lines 330–343): `Papers.arxiv_2403_11687.AssLipsel`.
  - Equations \eqref{eq:Jimp}--\eqref{eq:Jfix} (lines 352–364):
    `Papers.arxiv_2403_11687.AssLipsel.impConservativeDeriv`,
    `Papers.arxiv_2403_11687.AssLipsel.fixConservativeDeriv`,
    `Papers.arxiv_2403_11687.AssLipsel.impConservativeDeriv_subset_fixConservativeDeriv`,
    `Papers.arxiv_2403_11687.AssLipsel.isConservativeDeriv_fixConservativeDeriv`, and
    `Papers.arxiv_2403_11687.AssLipsel.isConservativeDeriv_impConservativeDeriv`.
  - Lemma `lm:glolipphi` (lines 368–382): `Papers.arxiv_2403_11687.AssLipsel.glolip_fixedPoint`.
  - Remark `rm:sumphi` (lines 385–389):
    `Papers.arxiv_2403_11687.sumSelection_isConservativeDeriv_and_glolip`.
  - Lemma `lm:Jimpfixbound` (lines 1061–1089):
    `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_inv_one_sub_le`,
    `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_impConservativeDeriv_le_fix`, and
    `Papers.arxiv_2403_11687.AssLipsel.setSupNorm_fixConservativeDeriv_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory TopologicalSpace Topology

/-! ### Assumption `ass:lipsel` and Selection Conservative Derivative -/

/-- Parametric piecewise $L$-Lipschitz smooth definable contraction assumptions on
$\Phi \colon \mathbb{R}^d \times O_\Lambda \to \mathbb{R}^d$ (Assumption `ass:lipsel`). -/
@[ext]
structure AssLipsel (D : Real.OMinimalStructure) (d m r : ℕ) where
  /-- Ambient open parameter domain $O_\Lambda \subset \mathbb{R}^m$. -/
  openLambda : Set (Euc m)
  /-- Parameter constraint set $\Lambda \subset O_\Lambda$. -/
  Λ : Set (Euc m)
  isOpen_O : IsOpen openLambda
  subset_O : Λ ⊆ openLambda
  nonempty_Λ : Λ.Nonempty
  isClosed_Λ : IsClosed Λ
  convex_Λ : Convex ℝ Λ
  /-- Finite family of smooth selection pieces $\Phi_1, \dots, \Phi_r$. -/
  phiSeq : Fin r → EucSum d m → Euc d
  /-- Classical Fréchet derivatives $\Phi'_1, \dots, \Phi'_r$ of the selection pieces. -/
  phiDerivSeq : Fin r → EucSum d m → (EucSum d m →L[ℝ] Euc d)
  /-- Continuous parametric fixed-point mapping $\Phi(u, \lambda)$. -/
  phi : EucSum d m → Euc d
  /-- Common Lipschitz constant $L \ge 0$ of the piece derivatives $\Phi'_i$. -/
  L : ℝ
  /-- Uniform contraction factor $q \in [0, 1)$ in the first variable. -/
  q : ℝ
  L_nonneg : 0 ≤ L
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  definable_Φ : IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) phi
  definable_Φ_seq : ∀ i : Fin r, IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) (phiSeq i)
  isSelection : IsContinuousSelection (snd2 d m ⁻¹' openLambda) phiSeq phi
  hasFDerivAt : ∀ i : Fin r, ∀ z ∈ snd2 d m ⁻¹' openLambda,
    HasFDerivAt (phiSeq i) (phiDerivSeq i z) z
  lip_deriv : ∀ i : Fin r, ∀ z₁ ∈ snd2 d m ⁻¹' openLambda, ∀ z₂ ∈ snd2 d m ⁻¹' openLambda,
    ‖phiDerivSeq i z₁ - phiDerivSeq i z₂‖ ≤ L * ‖z₁ - z₂‖
  contractive : ∀ u : Euc d, ∀ l ∈ openLambda,
    setSupNorm (block₁ '' selectionDeriv phiSeq phiDerivSeq phi (pair2 u l)) ≤ q

namespace AssLipsel

variable {D : Real.OMinimalStructure} {d m r : ℕ} (P : AssLipsel D d m r)

/-- Open product domain $\mathbb{R}^d \times O_\Lambda$ inside `EucSum d m`. -/
def domain : Set (EucSum d m) := snd2 d m ⁻¹' P.openLambda

lemma domain_def : P.domain = snd2 d m ⁻¹' P.openLambda := rfl

@[simp] lemma mem_domain_iff {z : EucSum d m} : z ∈ P.domain ↔ snd2 d m z ∈ P.openLambda := Iff.rfl

lemma isOpen_domain : IsOpen P.domain :=
  isOpen_snd2_preimage P.isOpen_O

lemma pair2_mem_domain {u : Euc d} {l : Euc m} (hl : l ∈ P.openLambda) :
    pair2 u l ∈ P.domain := by
  simpa [domain_def] using hl

/-- Selection conservative derivative $\D{\Phi}(u, \lambda)$ of \eqref{eq:product}. -/
noncomputable def DPhi (u : Euc d) (l : Euc m) : Set (EucSum d m →L[ℝ] Euc d) :=
  selectionDeriv P.phiSeq P.phiDerivSeq P.phi (pair2 u l)

lemma DPhi_def (u : Euc d) (l : Euc m) :
    P.DPhi u l = selectionDeriv P.phiSeq P.phiDerivSeq P.phi (pair2 u l) := rfl

/-- First partial conservative derivative $\D{\Phi,1}(u, \lambda)$. -/
noncomputable def DPhi₁ (u : Euc d) (l : Euc m) : Set (Euc d →L[ℝ] Euc d) :=
  block₁ '' P.DPhi u l

lemma DPhi₁_def (u : Euc d) (l : Euc m) : P.DPhi₁ u l = block₁ '' P.DPhi u l := rfl

/-- Second partial conservative derivative $\D{\Phi,2}(u, \lambda)$. -/
noncomputable def DPhi₂ (u : Euc d) (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  block₂ '' P.DPhi u l

lemma DPhi₂_def (u : Euc d) (l : Euc m) : P.DPhi₂ u l = block₂ '' P.DPhi u l := rfl

lemma nonempty_DPhi (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) :
    (P.DPhi u l).Nonempty := by
  rw [DPhi_def]
  exact nonempty_selectionDeriv P.phiDerivSeq P.isSelection (P.pair2_mem_domain hl)

lemma isCompact_DPhi (u : Euc d) (l : Euc m) : IsCompact (P.DPhi u l) := by
  rw [DPhi_def]
  exact isCompact_selectionDeriv P.phiSeq P.phiDerivSeq P.phi (pair2 u l)

lemma isBounded_DPhi (u : Euc d) (l : Euc m) : Bornology.IsBounded (P.DPhi u l) :=
  (P.isCompact_DPhi u l).isBounded

lemma nonempty_DPhi₁ (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) :
    (P.DPhi₁ u l).Nonempty :=
  (P.nonempty_DPhi u hl).image block₁

lemma nonempty_DPhi₂ (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) :
    (P.DPhi₂ u l).Nonempty :=
  (P.nonempty_DPhi u hl).image block₂

lemma isCompact_DPhi₁ (u : Euc d) (l : Euc m) : IsCompact (P.DPhi₁ u l) :=
  (P.isCompact_DPhi u l).image continuous_block₁

lemma isCompact_DPhi₂ (u : Euc d) (l : Euc m) : IsCompact (P.DPhi₂ u l) :=
  (P.isCompact_DPhi u l).image continuous_block₂

lemma isBounded_DPhi₁ (u : Euc d) (l : Euc m) : Bornology.IsBounded (P.DPhi₁ u l) :=
  (P.isCompact_DPhi₁ u l).isBounded

lemma isBounded_DPhi₂ (u : Euc d) (l : Euc m) : Bornology.IsBounded (P.DPhi₂ u l) :=
  (P.isCompact_DPhi₂ u l).isBounded

lemma setSupNorm_DPhi₁_le (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) :
    setSupNorm (P.DPhi₁ u l) ≤ P.q := by
  rw [DPhi₁_def, DPhi_def]
  exact P.contractive u l hl

lemma norm_block₁_le_of_mem_DPhi {u : Euc d} {l : Euc m} (hl : l ∈ P.openLambda)
    {M : EucSum d m →L[ℝ] Euc d} (hM : M ∈ P.DPhi u l) :
    ‖block₁ M‖ ≤ P.q :=
  (norm_le_setSupNorm (P.isBounded_DPhi₁ u l) (mem_image_of_mem block₁ hM)).trans
    (P.setSupNorm_DPhi₁_le u hl)

private lemma continuousOn_phiDerivSeq (i : Fin r) : ContinuousOn (P.phiDerivSeq i) P.domain :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨P.L, P.L_nonneg⟩) fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact P.lip_deriv i z₁ hz₁ z₂ hz₂).continuousOn

/-- `selectionDeriv P.phiSeq P.phiDerivSeq P.phi` is a conservative derivative of `P.phi` on
`P.domain`. -/
theorem isConservativeDeriv_Phi :
    IsConservativeDeriv P.domain P.phi (selectionDeriv P.phiSeq P.phiDerivSeq P.phi) :=
  isConservativeDeriv_selectionDeriv P.isOpen_domain P.isSelection P.hasFDerivAt
    P.continuousOn_phiDerivSeq

/-- `selectionDeriv P.phiSeq P.phiDerivSeq P.phi` is locally bounded on `P.domain`. -/
theorem locallyBoundedOn_DPhi :
    LocallyBoundedOn P.domain (selectionDeriv P.phiSeq P.phiDerivSeq P.phi) :=
  locallyBoundedOn_selectionDeriv P.isOpen_domain P.continuousOn_phiDerivSeq

/-! ### Fixed-Point Solution Map $w(\lambda)$ -/

/-- For each $\lambda \in O_\Lambda$, $u \mapsto \Phi(u, \lambda)$ is a $q$-contraction on
`Euc d`. -/
theorem contractingWith_slice {l : Euc m} (hl : l ∈ P.openLambda) :
    ContractingWith ⟨P.q, P.q_nonneg⟩ (fun u : Euc d ↦ P.phi (pair2 u l)) := by
  refine ⟨Subtype.coe_lt_coe.mp P.q_lt_one, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hslice := isConservativeDeriv_comp_slice P.isConservativeDeriv_Phi P.locallyBoundedOn_DPhi l
  have huniv : {u : Euc d | pair2 u l ∈ P.domain} = Set.univ := by
    ext u; simp [hl]
  rw [huniv] at hslice
  have hbound : ∀ u ∈ (Set.univ : Set (Euc d)),
      setSupNorm (block₁ '' selectionDeriv P.phiSeq P.phiDerivSeq P.phi (pair2 u l)) ≤ P.q :=
    fun u _ ↦ P.contractive u l hl
  rw [dist_eq_norm, dist_eq_norm]
  exact hslice.norm_sub_le convex_univ hbound (Set.mem_univ u₁) (Set.mem_univ u₂)

/-- Unique fixed-point solution map $w(\lambda)$ solving $w(\lambda) = \Phi(w(\lambda), \lambda)$
for $\lambda \in O_\Lambda$ (defaulting to `0` outside $O_\Lambda$). -/
noncomputable def fixedPointSol (l : Euc m) : Euc d :=
  @dite (Euc d) (l ∈ P.openLambda) (Classical.dec _)
    (fun hl ↦ (P.contractingWith_slice hl).fixedPoint (fun u : Euc d ↦ P.phi (pair2 u l)))
    (fun _ ↦ 0)

lemma fixedPointSol_def (l : Euc m) :
    P.fixedPointSol l =
      @dite (Euc d) (l ∈ P.openLambda) (Classical.dec _)
        (fun hl ↦ (P.contractingWith_slice hl).fixedPoint (fun u : Euc d ↦ P.phi (pair2 u l)))
        (fun _ ↦ 0) := rfl

/-- Fixed-point equation $\Phi(w(\lambda), \lambda) = w(\lambda)$ for $\lambda \in O_\Lambda$. -/
theorem fixedPointSol_eq {l : Euc m} (hl : l ∈ P.openLambda) :
    P.phi (pair2 (P.fixedPointSol l) l) = P.fixedPointSol l := by
  rw [fixedPointSol_def, dite_eq_left hl]
  exact (P.contractingWith_slice hl).fixedPoint_isFixedPt

/-- Any fixed point $u = \Phi(u, \lambda)$ for $\lambda \in O_\Lambda$ equals
`P.fixedPointSol l`. -/
theorem fixedPointSol_eq_of_eq {l : Euc m} (hl : l ∈ P.openLambda) {u : Euc d}
    (hu : P.phi (pair2 u l) = u) :
    P.fixedPointSol l = u := by
  rw [fixedPointSol_def, dite_eq_left hl]
  exact ((P.contractingWith_slice hl).fixedPoint_unique hu).symm

/-- Existence and uniqueness of the fixed point $w(\lambda) = \Phi(w(\lambda), \lambda)$ for
$\lambda \in O_\Lambda$. -/
theorem existsUnique_fixedPointSol {l : Euc m} (hl : l ∈ P.openLambda) :
    ∃! w : Euc d, P.phi (pair2 w l) = w :=
  ⟨P.fixedPointSol l, P.fixedPointSol_eq hl, fun _ hy ↦ (P.fixedPointSol_eq_of_eq hl hy).symm⟩

/-! ### Implicit and Fixed-Point Conservative Derivatives (`eq:Jimp` and `eq:Jfix`) -/

/-- Implicit conservative derivative
$\D{w}^{\imp}(\lambda) = \{(I - A_1)^{-1} A_2 \mid [A_1, A_2] \in \D{\Phi}(w(\lambda), \lambda)\}$
of \eqref{eq:Jimp}. -/
noncomputable def impConservativeDeriv (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  {X | ∃ M ∈ P.DPhi (P.fixedPointSol l) l, X = (linv (1 - block₁ M)).comp (block₂ M)}

lemma impConservativeDeriv_def (l : Euc m) :
    P.impConservativeDeriv l =
      {X | ∃ M ∈ P.DPhi (P.fixedPointSol l) l, X = (linv (1 - block₁ M)).comp (block₂ M)} := rfl

lemma mem_impConservativeDeriv_iff (l : Euc m) (X : Euc m →L[ℝ] Euc d) :
    X ∈ P.impConservativeDeriv l ↔
      ∃ M ∈ P.DPhi (P.fixedPointSol l) l, X = (linv (1 - block₁ M)).comp (block₂ M) :=
  Iff.rfl

/-- Compact-valued fixed-point conservative derivative $\D{w}^{\fix}(\lambda)$ of
\eqref{eq:Jfix} as the unique fixed point of `affineCompactMap`. -/
noncomputable def fixConservativeDerivCompact (l : Euc m) :
    NonemptyCompacts (Euc m →L[ℝ] Euc d) :=
  @dite (NonemptyCompacts (Euc m →L[ℝ] Euc d)) (l ∈ P.openLambda) (Classical.dec _)
    (fun hl ↦
      let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
        ⟨⟨P.DPhi (P.fixedPointSol l) l, P.isCompact_DPhi (P.fixedPointSol l) l⟩,
          P.nonempty_DPhi (P.fixedPointSol l) hl⟩
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A P.q_nonneg P.q_lt_one
        (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl)))
    (fun _ ↦ ⟨⟨{0}, isCompact_singleton⟩, Set.singleton_nonempty 0⟩)

/-- Fixed-point conservative derivative
$\D{w}^{\fix}(\lambda) = \mathrm{fix}[\D{\Phi}(w(\lambda), \lambda)]$ of \eqref{eq:Jfix}. -/
noncomputable def fixConservativeDeriv (l : Euc m) : Set (Euc m →L[ℝ] Euc d) :=
  (P.fixConservativeDerivCompact l : Set (Euc m →L[ℝ] Euc d))

lemma fixConservativeDeriv_def (l : Euc m) :
    P.fixConservativeDeriv l = (P.fixConservativeDerivCompact l : Set (Euc m →L[ℝ] Euc d)) := rfl

lemma nonempty_fixConservativeDeriv (l : Euc m) : (P.fixConservativeDeriv l).Nonempty :=
  (P.fixConservativeDerivCompact l).nonempty

lemma isCompact_fixConservativeDeriv (l : Euc m) : IsCompact (P.fixConservativeDeriv l) :=
  (P.fixConservativeDerivCompact l).isCompact

lemma isBounded_fixConservativeDeriv (l : Euc m) :
    Bornology.IsBounded (P.fixConservativeDeriv l) :=
  (P.isCompact_fixConservativeDeriv l).isBounded

/-- Fixed-point identity
$\D{w}^{\fix}(\lambda) = \D{\Phi}(w(\lambda), \lambda)(\D{w}^{\fix}(\lambda))$ for
$\lambda \in O_\Lambda$. -/
theorem fixConservativeDeriv_eq_affineSetMap {l : Euc m} (hl : l ∈ P.openLambda) :
    affineSetMap (P.DPhi (P.fixedPointSol l) l) (P.fixConservativeDeriv l) =
      P.fixConservativeDeriv l := by
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨P.DPhi (P.fixedPointSol l) l, P.isCompact_DPhi (P.fixedPointSol l) l⟩,
      P.nonempty_DPhi (P.fixedPointSol l) hl⟩
  have hspec := (Classical.choose_spec (existsUnique_fixedPoint_affineCompactMap A P.q_nonneg
    P.q_lt_one (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl))).1.1
  have hcomp : P.fixConservativeDerivCompact l =
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A P.q_nonneg P.q_lt_one
        (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl)) := by
    dsimp only [fixConservativeDerivCompact]
    rw [dite_eq_left hl]
  have hset := congrArg (fun K : NonemptyCompacts (Euc m →L[ℝ] Euc d) ↦
    (K : Set (Euc m →L[ℝ] Euc d))) (hcomp ▸ hspec)
  rw [coe_affineCompactMap, ← fixConservativeDeriv_def] at hset
  exact hset

/-- Uniqueness of $\D{w}^{\fix}(\lambda)$ among nonempty compact sets satisfying
$\mathcal{X} = \D{\Phi}(w(\lambda), \lambda)(\mathcal{X})$. -/
theorem fixConservativeDeriv_unique {l : Euc m} (hl : l ∈ P.openLambda)
    {X : Set (Euc m →L[ℝ] Euc d)} (hXne : X.Nonempty) (hXc : IsCompact X)
    (hXfix : affineSetMap (P.DPhi (P.fixedPointSol l) l) X = X) :
    X = P.fixConservativeDeriv l := by
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨P.DPhi (P.fixedPointSol l) l, P.isCompact_DPhi (P.fixedPointSol l) l⟩,
      P.nonempty_DPhi (P.fixedPointSol l) hl⟩
  let XK : NonemptyCompacts (Euc m →L[ℝ] Euc d) := ⟨⟨X, hXc⟩, hXne⟩
  have hXKfix : affineCompactMap A XK = XK := NonemptyCompacts.ext hXfix
  have hfixK : affineCompactMap A (P.fixConservativeDerivCompact l) =
      P.fixConservativeDerivCompact l :=
    NonemptyCompacts.ext (P.fixConservativeDeriv_eq_affineSetMap hl)
  have hc : ContractingWith ⟨P.q, P.q_nonneg⟩ (affineCompactMap A) :=
    contractingWith_affineCompactMap A P.q_nonneg P.q_lt_one
      (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl)
  have heqK : XK = P.fixConservativeDerivCompact l :=
    (hc.fixedPoint_unique hXKfix).trans (hc.fixedPoint_unique hfixK).symm
  exact congrArg (fun K : NonemptyCompacts (Euc m →L[ℝ] Euc d) ↦
    (K : Set (Euc m →L[ℝ] Euc d))) heqK

/-- Inclusion $\D{w}^{\imp}(\lambda) \subset \D{w}^{\fix}(\lambda)$ for $\lambda \in O_\Lambda$
(line 364). -/
theorem impConservativeDeriv_subset_fixConservativeDeriv {l : Euc m} (hl : l ∈ P.openLambda) :
    P.impConservativeDeriv l ⊆ P.fixConservativeDeriv l := by
  intro X hX
  rw [mem_impConservativeDeriv_iff] at hX
  obtain ⟨M, hM, rfl⟩ := hX
  set B : Euc d →L[ℝ] Euc d := 1 - block₁ M
  have hM1 : ‖block₁ M‖ < 1 := (P.norm_block₁_le_of_mem_DPhi hl hM).trans_lt P.q_lt_one
  have hBunit : IsUnit B := isUnit_one_sub_of_norm_lt_one (block₁ M) hM1
  set X : Euc m →L[ℝ] Euc d := (linv B).comp (block₂ M)
  have hX_fix_pt : (block₁ M).comp X + block₂ M = X := by
    have h1 : B.comp X = block₂ M := by
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, linv_def,
        Ring.mul_inverse_cancel B hBunit]
      ext v
      simp
    have h2 : B.comp X = X - (block₁ M).comp X := by
      ext v
      simp [B]
    rw [h2] at h1
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h1).symm
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨P.DPhi (P.fixedPointSol l) l, P.isCompact_DPhi (P.fixedPointSol l) l⟩,
      P.nonempty_DPhi (P.fixedPointSol l) hl⟩
  let X₀ : NonemptyCompacts (Euc m →L[ℝ] Euc d) :=
    ⟨⟨{X}, isCompact_singleton⟩, Set.singleton_nonempty X⟩
  have hmem_iter : ∀ n : ℕ, X ∈ ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d)) := by
    intro n
    induction n with
    | zero => simp [X₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', coe_affineCompactMap, mem_affineSetMap_iff]
      exact ⟨M, hM, X, ih, hX_fix_pt.symm⟩
  have hc : ContractingWith ⟨P.q, P.q_nonneg⟩ (affineCompactMap A) :=
    contractingWith_affineCompactMap A P.q_nonneg P.q_lt_one
      (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl)
  have hfixK : affineCompactMap A (P.fixConservativeDerivCompact l) =
      P.fixConservativeDerivCompact l :=
    NonemptyCompacts.ext (P.fixConservativeDeriv_eq_affineSetMap hl)
  have htendsto : Tendsto (fun n ↦ (affineCompactMap A)^[n] X₀) atTop
      (𝓝 (P.fixConservativeDerivCompact l)) := by
    have h1 := hc.tendsto_iterate_fixedPoint X₀
    have h2 : P.fixConservativeDerivCompact l = hc.fixedPoint := hc.fixedPoint_unique hfixK
    exact h2 ▸ h1
  have hdist_lim : Tendsto (fun n ↦
      Metric.hausdorffDist ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d))
        (P.fixConservativeDeriv l)) atTop (𝓝 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.mp htendsto
    refine h1.congr fun n ↦ ?_
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, fixConservativeDeriv_def]
  have hinf_zero : Metric.infDist X (P.fixConservativeDeriv l) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine ge_of_tendsto' hdist_lim fun n ↦ ?_
    have hfin : Metric.hausdorffEDist
        ((affineCompactMap A)^[n] X₀ : Set (Euc m →L[ℝ] Euc d))
        (P.fixConservativeDeriv l) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((affineCompactMap A)^[n] X₀).nonempty
        (P.nonempty_fixConservativeDeriv l)
        ((affineCompactMap A)^[n] X₀).isCompact.isBounded
        (P.isBounded_fixConservativeDeriv l)
    exact Metric.infDist_le_hausdorffDist_of_mem (hmem_iter n) hfin
  exact (P.isCompact_fixConservativeDeriv l).isClosed.mem_iff_infDist_zero
    (P.nonempty_fixConservativeDeriv l) |>.mpr hinf_zero

lemma nonempty_impConservativeDeriv {l : Euc m} (hl : l ∈ P.openLambda) :
    (P.impConservativeDeriv l).Nonempty := by
  obtain ⟨M, hM⟩ := P.nonempty_DPhi (P.fixedPointSol l) hl
  exact ⟨(linv (1 - block₁ M)).comp (block₂ M), M, hM, rfl⟩

lemma isCompact_impConservativeDeriv {l : Euc m} (hl : l ∈ P.openLambda) :
    IsCompact (P.impConservativeDeriv l) := by
  let U : Set (EucSum d m →L[ℝ] Euc d) := {M | ‖block₁ M‖ < 1}
  let φ : (EucSum d m →L[ℝ] Euc d) → (Euc m →L[ℝ] Euc d) :=
    fun M ↦ (linv (1 - block₁ M)).comp (block₂ M)
  have hU_open : IsOpen U := isOpen_lt continuous_block₁.norm continuous_const
  have hφ_cont : ContinuousOn φ U := by
    rw [Metric.continuousOn_iff]
    intro M₀ hM₀ ε hε
    have hM₀_lt : ‖block₁ M₀‖ < 1 := hM₀
    set c : ℝ := (1 - ‖block₁ M₀‖)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (sub_pos.mpr hM₀_lt)
    have hB₀_unit : IsUnit (1 - block₁ M₀) := isUnit_one_sub_of_norm_lt_one (block₁ M₀) hM₀_lt
    have hlinv₀ : ‖linv (1 - block₁ M₀)‖ ≤ c :=
      norm_linv_one_sub_le (block₁ M₀) le_rfl hM₀_lt
    set r₀ : ℝ := (1 - ‖block₁ M₀‖) / 2
    have hr₀_pos : 0 < r₀ := half_pos (sub_pos.mpr hM₀_lt)
    set C₁ : ℝ := (2 * c) * c
    set denom : ℝ := C₁ * (‖block₂ M₀‖ + 1) + c + 1
    have hdenom_pos : 0 < denom := by positivity
    refine ⟨min (min r₀ 1) (ε / denom), lt_min (lt_min hr₀_pos zero_lt_one)
      (div_pos hε hdenom_pos), fun M _ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hlt_r₀ : ‖M - M₀‖ < r₀ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlt_one : ‖M - M₀‖ < 1 := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hlt_eps : ‖M - M₀‖ < ε / denom := hdist.trans_le (min_le_right _ _)
    have hb1_diff : ‖block₁ M - block₁ M₀‖ ≤ ‖M - M₀‖ := by
      have hsub : block₁ M - block₁ M₀ = block₁ (M - M₀) := by ext v; rfl
      rw [hsub]
      exact norm_block₁_le (M - M₀)
    have hb2_diff : ‖block₂ M - block₂ M₀‖ ≤ ‖M - M₀‖ := by
      have hsub : block₂ M - block₂ M₀ = block₂ (M - M₀) := by ext v; rfl
      rw [hsub]
      exact norm_block₂_le (M - M₀)
    have hb1_le : ‖block₁ M‖ ≤ 1 - r₀ := by
      calc ‖block₁ M‖
          = ‖block₁ M₀ + (block₁ M - block₁ M₀)‖ := by congr 1; abel
        _ ≤ ‖block₁ M₀‖ + ‖block₁ M - block₁ M₀‖ := norm_add_le _ _
        _ ≤ ‖block₁ M₀‖ + ‖M - M₀‖ := add_le_add le_rfl hb1_diff
        _ ≤ ‖block₁ M₀‖ + r₀ := add_le_add le_rfl hlt_r₀.le
        _ = 1 - r₀ := by dsimp only [r₀]; ring
    have h1r₀_lt : 1 - r₀ < 1 := sub_lt_self 1 hr₀_pos
    have hB_unit : IsUnit (1 - block₁ M) :=
      isUnit_one_sub_of_norm_lt_one (block₁ M) (hb1_le.trans_lt h1r₀_lt)
    have hlinv : ‖linv (1 - block₁ M)‖ ≤ 2 * c := by
      have h1 : (1 - (1 - r₀))⁻¹ = 2 * c := by
        dsimp only [r₀, c]
        have hne : 1 - ‖block₁ M₀‖ ≠ 0 := (sub_pos.mpr hM₀_lt).ne'
        field_simp [hne]; ring
      exact (norm_linv_one_sub_le (block₁ M) hb1_le h1r₀_lt).trans_eq h1
    have hlinv_diff : ‖linv (1 - block₁ M) - linv (1 - block₁ M₀)‖ ≤ C₁ * ‖M - M₀‖ := by
      rw [linv_sub_linv hB_unit hB₀_unit]
      have hsub1 : (1 - block₁ M₀) - (1 - block₁ M) = block₁ M - block₁ M₀ := by abel
      rw [hsub1]
      calc ‖linv (1 - block₁ M) * (block₁ M - block₁ M₀) * linv (1 - block₁ M₀)‖
          ≤ ‖linv (1 - block₁ M) * (block₁ M - block₁ M₀)‖ * ‖linv (1 - block₁ M₀)‖ :=
              norm_mul_le _ _
        _ ≤ (‖linv (1 - block₁ M)‖ * ‖block₁ M - block₁ M₀‖) * ‖linv (1 - block₁ M₀)‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((2 * c) * ‖M - M₀‖) * c :=
              mul_le_mul (mul_le_mul hlinv hb1_diff (norm_nonneg _) (by positivity))
                hlinv₀ (norm_nonneg _) (by positivity)
        _ = C₁ * ‖M - M₀‖ := by dsimp only [C₁]; ring
    have hb2_le : ‖block₂ M‖ ≤ ‖block₂ M₀‖ + 1 := by
      calc ‖block₂ M‖
          = ‖block₂ M₀ + (block₂ M - block₂ M₀)‖ := by congr 1; abel
        _ ≤ ‖block₂ M₀‖ + ‖block₂ M - block₂ M₀‖ := norm_add_le _ _
        _ ≤ ‖block₂ M₀‖ + ‖M - M₀‖ := add_le_add le_rfl hb2_diff
        _ ≤ ‖block₂ M₀‖ + 1 := add_le_add le_rfl hlt_one.le
    calc ‖φ M - φ M₀‖
        = ‖(linv (1 - block₁ M) - linv (1 - block₁ M₀)).comp (block₂ M) +
            (linv (1 - block₁ M₀)).comp (block₂ M - block₂ M₀)‖ := by
            congr 1; ext v; simp [φ]
      _ ≤ ‖(linv (1 - block₁ M) - linv (1 - block₁ M₀)).comp (block₂ M)‖ +
            ‖(linv (1 - block₁ M₀)).comp (block₂ M - block₂ M₀)‖ := norm_add_le _ _
      _ ≤ ‖linv (1 - block₁ M) - linv (1 - block₁ M₀)‖ * ‖block₂ M‖ +
            ‖linv (1 - block₁ M₀)‖ * ‖block₂ M - block₂ M₀‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (C₁ * ‖M - M₀‖) * (‖block₂ M₀‖ + 1) + c * ‖M - M₀‖ :=
            add_le_add
              (mul_le_mul hlinv_diff hb2_le (norm_nonneg _) (by positivity))
              (mul_le_mul hlinv₀ hb2_diff (norm_nonneg _) hc_pos.le)
      _ ≤ denom * ‖M - M₀‖ := by
            dsimp only [denom]
            nlinarith [norm_nonneg (M - M₀)]
      _ < denom * (ε / denom) := mul_lt_mul_of_pos_left hlt_eps hdenom_pos
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  have hsub : P.DPhi (P.fixedPointSol l) l ⊆ U := fun M hM ↦
    (P.norm_block₁_le_of_mem_DPhi hl hM).trans_lt P.q_lt_one
  have himg : P.impConservativeDeriv l = φ '' P.DPhi (P.fixedPointSol l) l := by
    ext X
    simp only [impConservativeDeriv_def, mem_ofPred_eq, mem_image, φ]
    exact ⟨fun ⟨M, hM, hEq⟩ ↦ ⟨M, hM, hEq.symm⟩, fun ⟨M, hM, hEq⟩ ↦ ⟨M, hM, hEq.symm⟩⟩
  rw [himg]
  exact (P.isCompact_DPhi (P.fixedPointSol l) l).image_of_continuousOn (hφ_cont.mono hsub)

lemma isBounded_impConservativeDeriv {l : Euc m} (hl : l ∈ P.openLambda) :
    Bornology.IsBounded (P.impConservativeDeriv l) :=
  (P.isCompact_impConservativeDeriv hl).isBounded

/-! ### Sup-Norm Bounds (`lm:Jimpfixbound`) -/

/-- **Lemma `lm:Jimpfixbound` (part 1)**: For every
$(u, \lambda) \in \mathbb{R}^d \times O_\Lambda$,
$$\lVert (I - \D{\Phi,1}(u, \lambda))^{-1} \rVert_{\sup} \le \frac{1}{1 - q}.$$ -/
theorem setSupNorm_inv_one_sub_le (u : Euc d) {l : Euc m} (hl : l ∈ P.openLambda) :
    setSupNorm (setInv ((fun A : Euc d →L[ℝ] Euc d ↦ 1 - A) '' P.DPhi₁ u l)) ≤
      (1 - P.q)⁻¹ := by
  have h1q : 0 ≤ (1 - P.q)⁻¹ := inv_nonneg.mpr (sub_pos.mpr P.q_lt_one).le
  refine setSupNorm_le h1q ?_
  rintro _ ⟨_, ⟨A₁, hA₁, rfl⟩, rfl⟩
  have hA₁_le : ‖A₁‖ ≤ P.q :=
    (norm_le_setSupNorm (P.isBounded_DPhi₁ u l) hA₁).trans (P.setSupNorm_DPhi₁_le u hl)
  exact norm_linv_one_sub_le A₁ hA₁_le P.q_lt_one

/-- **Lemma `lm:Jimpfixbound` (part 2)**:
$\lVert \D{w}^{\imp}(\lambda) \rVert_{\sup} \le \lVert \D{w}^{\fix}(\lambda) \rVert_{\sup}$. -/
theorem setSupNorm_impConservativeDeriv_le_fix {l : Euc m} (hl : l ∈ P.openLambda) :
    setSupNorm (P.impConservativeDeriv l) ≤ setSupNorm (P.fixConservativeDeriv l) := by
  refine setSupNorm_le (setSupNorm_nonneg _) fun X hX ↦ ?_
  exact norm_le_setSupNorm (P.isBounded_fixConservativeDeriv l)
    (P.impConservativeDeriv_subset_fixConservativeDeriv hl hX)

/-- **Lemma `lm:Jimpfixbound` (part 3)**:
$\lVert \D{w}^{\fix}(\lambda) \rVert_{\sup} \le
\frac{\lVert \D{\Phi,2}(w(\lambda), \lambda) \rVert_{\sup}}{1 - q}$. -/
theorem setSupNorm_fixConservativeDeriv_le {l : Euc m} (hl : l ∈ P.openLambda) :
    setSupNorm (P.fixConservativeDeriv l) ≤
      setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) / (1 - P.q) := by
  let A : NonemptyCompacts (EucSum d m →L[ℝ] Euc d) :=
    ⟨⟨P.DPhi (P.fixedPointSol l) l, P.isCompact_DPhi (P.fixedPointSol l) l⟩,
      P.nonempty_DPhi (P.fixedPointSol l) hl⟩
  have hspec := (Classical.choose_spec (existsUnique_fixedPoint_affineCompactMap A P.q_nonneg
    P.q_lt_one (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl))).1.2
  have hcomp : P.fixConservativeDerivCompact l =
      Classical.choose (existsUnique_fixedPoint_affineCompactMap A P.q_nonneg P.q_lt_one
        (P.setSupNorm_DPhi₁_le (P.fixedPointSol l) hl)) := by
    dsimp only [fixConservativeDerivCompact]
    rw [dite_eq_left hl]
  rw [← hcomp] at hspec
  change setSupNorm (P.fixConservativeDeriv l) ≤
    setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) / (1 - P.q) at hspec
  exact hspec

/-! ### Global Piecewise Lipschitz Excess Bound at $w(\lambda)$ (`lm:glolipphi`) -/

/-- **Lemma `lm:glolipphi`**: For every $\lambda \in \Lambda$ (and in fact every
$\lambda \in O_\Lambda$), there exists $R_\lambda > 0$ such that for every $u \in \mathbb{R}^d$,
$$\gap(\D{\Phi}(u, \lambda), \D{\Phi}(w(\lambda), \lambda)) \le
C_\lambda(u) \lVert u - w(\lambda) \rVert,$$
where $C_\lambda(u) = L$ if $\lVert u - w(\lambda) \rVert \le R_\lambda$ and
$C_\lambda(u) = L + M_\lambda / R_\lambda$ otherwise, with
$M_\lambda = \max_{i \in [r]} \min_{j \in I_\Phi(w(\lambda), \lambda)}
\lVert \Phi'_i(w(\lambda), \lambda) - \Phi'_j(w(\lambda), \lambda) \rVert$. -/
theorem glolip_fixedPoint {l : Euc m} (hl : l ∈ P.openLambda) :
    ∃ R_l > 0, ∀ u : Euc d,
      excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) ≤
        (if ‖u - P.fixedPointSol l‖ ≤ R_l then P.L
          else P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
            (pair2 (P.fixedPointSol l) l) / R_l) *
          ‖u - P.fixedPointSol l‖ := by
  obtain ⟨R_l, hR_pos, hR_bound⟩ := glolip_selectionDeriv P.L_nonneg P.isSelection
    P.hasFDerivAt P.lip_deriv (P.pair2_mem_domain hl)
  refine ⟨R_l, hR_pos, fun u ↦ ?_⟩
  have h1 := hR_bound (pair2 u l) (P.pair2_mem_domain hl)
  have hsub : pair2 (P.fixedPointSol l) l - pair2 u l =
      pair2 (P.fixedPointSol l - u) (0 : Euc m) := by
    rw [pair2_sub, sub_self]
  have hnorm : ‖pair2 (P.fixedPointSol l) l - pair2 u l‖ = ‖u - P.fixedPointSol l‖ := by
    rw [hsub, norm_pair2_left_zero, norm_sub_rev]
  rw [hnorm] at h1
  simpa only [DPhi_def] using h1

/-! ### Path Differentiability of $w(\lambda)$ (`eq:Jimp` and `eq:Jfix`) -/

/-- The fixed-point solution map $w(\lambda)$ is locally Lipschitz on $O_\Lambda$. -/
theorem locallyLipschitzOn_fixedPointSol :
    LocallyLipschitzOn P.openLambda P.fixedPointSol := by
  intro l₀ hl₀
  set w₀ : Euc d := P.fixedPointSol l₀
  obtain ⟨K, W, hW, hLipW⟩ := P.isConservativeDeriv_Phi.locallyLipschitzOn (P.pair2_mem_domain hl₀)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hW
  obtain ⟨W₀, hW₀, hW₀dom⟩ := hW
  obtain ⟨δ, hδ_pos, hball_W₀⟩ := Metric.isOpen_iff.mp P.isOpen_domain (pair2 w₀ l₀)
    (P.pair2_mem_domain hl₀)
  obtain ⟨δ', hδ'_pos, hball_W₀'⟩ := Metric.mem_nhds_iff.mp hW₀
  set ρ : ℝ := min δ δ'
  have hρ_pos : 0 < ρ := lt_min hδ_pos hδ'_pos
  have hball_sub : Metric.ball (pair2 w₀ l₀) ρ ⊆ W := fun z hz ↦
    hW₀dom ⟨hball_W₀' (Metric.ball_subset_ball (min_le_right _ _) hz),
      hball_W₀ (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
  have hLip_ball : LipschitzOnWith K P.phi (Metric.ball (pair2 w₀ l₀) ρ) :=
    hLipW.mono hball_sub
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  set K_w : ℝ := (K : ℝ) / (1 - P.q)
  have hK_w0 : 0 ≤ K_w := div_nonneg K.2 h1q_pos.le
  set δ₁ : ℝ := min (ρ / 2) ((ρ / 2) * (1 - P.q) / ((K : ℝ) + 1))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hρ_pos)
    (div_pos (mul_pos (half_pos hρ_pos) h1q_pos) (by positivity))
  have hO_ball : ∃ δ₂ > 0, Metric.ball l₀ δ₂ ⊆ P.openLambda :=
    Metric.isOpen_iff.mp P.isOpen_O l₀ hl₀
  obtain ⟨δ₂, hδ₂_pos, hball_O⟩ := hO_ball
  set r₀ : ℝ := min δ₁ δ₂
  have hr₀_pos : 0 < r₀ := lt_min hδ₁_pos hδ₂_pos
  have hpt : ∀ l ∈ Metric.ball l₀ r₀, ‖P.fixedPointSol l - w₀‖ ≤ K_w * ‖l - l₀‖ := by
    intro l hl_ball
    have hl_O : l ∈ P.openLambda := hball_O (Metric.ball_subset_ball (min_le_right _ _) hl_ball)
    have hl_dist : ‖l - l₀‖ < ρ / 2 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hl_ball).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz₁_ball : pair2 w₀ l ∈ Metric.ball (pair2 w₀ l₀) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, pair2_sub, sub_self, norm_pair2_zero_right]
      linarith
    have hz₀_ball : pair2 w₀ l₀ ∈ Metric.ball (pair2 w₀ l₀) ρ :=
      Metric.mem_ball_self hρ_pos
    have hΦ_diff : ‖P.phi (pair2 w₀ l) - w₀‖ ≤ (K : ℝ) * ‖l - l₀‖ := by
      have hw₀_eq : P.phi (pair2 w₀ l₀) = w₀ := P.fixedPointSol_eq hl₀
      have h1 := hLip_ball.dist_le_mul (pair2 w₀ l) hz₁_ball (pair2 w₀ l₀) hz₀_ball
      rw [dist_eq_norm, dist_eq_norm, pair2_sub, sub_self, norm_pair2_zero_right, hw₀_eq] at h1
      exact h1
    have hcontr : ‖P.phi (pair2 (P.fixedPointSol l) l) - P.phi (pair2 w₀ l)‖ ≤
        P.q * ‖P.fixedPointSol l - w₀‖ := by
      have h1 := (P.contractingWith_slice hl_O).2.dist_le_mul (P.fixedPointSol l) w₀
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1
    have htri : ‖P.fixedPointSol l - w₀‖ ≤
        P.q * ‖P.fixedPointSol l - w₀‖ + (K : ℝ) * ‖l - l₀‖ := by
      calc ‖P.fixedPointSol l - w₀‖
          = ‖(P.phi (pair2 (P.fixedPointSol l) l) - P.phi (pair2 w₀ l)) +
              (P.phi (pair2 w₀ l) - w₀)‖ := by
              rw [P.fixedPointSol_eq hl_O]; congr 1; abel
        _ ≤ ‖P.phi (pair2 (P.fixedPointSol l) l) - P.phi (pair2 w₀ l)‖ +
              ‖P.phi (pair2 w₀ l) - w₀‖ := norm_add_le _ _
        _ ≤ P.q * ‖P.fixedPointSol l - w₀‖ + (K : ℝ) * ‖l - l₀‖ :=
              add_le_add hcontr hΦ_diff
    have h1q_mul : (1 - P.q) * ‖P.fixedPointSol l - w₀‖ ≤ (K : ℝ) * ‖l - l₀‖ := by
      linarith
    exact ((le_div_iff₀' h1q_pos).mpr h1q_mul).trans_eq (mul_div_right_comm _ _ _)
  refine ⟨⟨K_w, hK_w0⟩, Metric.ball l₀ r₀,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds l₀ hr₀_pos),
    LipschitzOnWith.of_dist_le_mul fun l₁ hl₁ l₂ hl₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hl₁_O : l₁ ∈ P.openLambda := hball_O (Metric.ball_subset_ball (min_le_right _ _) hl₁)
  have hl₂_O : l₂ ∈ P.openLambda := hball_O (Metric.ball_subset_ball (min_le_right _ _) hl₂)
  have hl₁_dist : ‖l₁ - l₀‖ < ρ / 2 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hl₁).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hl₂_dist : ‖l₂ - l₀‖ < ρ / 2 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hl₂).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hl₂_δ₁ : ‖l₂ - l₀‖ < (ρ / 2) * (1 - P.q) / ((K : ℝ) + 1) := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hl₂).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw₂_dist : ‖P.fixedPointSol l₂ - w₀‖ < ρ / 2 := by
    have h1 := hpt l₂ hl₂
    have hK_lt : (K : ℝ) < (K : ℝ) + 1 := lt_add_one (K : ℝ)
    have h2 : K_w * ‖l₂ - l₀‖ < ρ / 2 := by
      dsimp only [K_w]
      rcases eq_or_lt_of_le K.2 with hK0 | hKpos
      · have hK0' : (K : ℝ) = 0 := hK0.symm
        rw [hK0', zero_div, zero_mul]
        exact half_pos hρ_pos
      · have hpos_den : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        calc ((K : ℝ) / (1 - P.q)) * ‖l₂ - l₀‖
            < ((K : ℝ) / (1 - P.q)) * ((ρ / 2) * (1 - P.q) / ((K : ℝ) + 1)) :=
                mul_lt_mul_of_pos_left hl₂_δ₁ (div_pos hKpos h1q_pos)
          _ = (ρ / 2) * ((K : ℝ) / ((K : ℝ) + 1)) := by
                field_simp [h1q_pos.ne', hpos_den.ne']
          _ ≤ (ρ / 2) * 1 := by
                gcongr
                exact (div_le_one hpos_den).mpr hK_lt.le
          _ = ρ / 2 := mul_one _
    exact h1.trans_lt h2
  have hz₁₂_ball : pair2 (P.fixedPointSol l₂) l₁ ∈ Metric.ball (pair2 w₀ l₀) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, pair2_sub]
    have hsq : ‖pair2 (P.fixedPointSol l₂ - w₀) (l₁ - l₀)‖ ≤
        ‖P.fixedPointSol l₂ - w₀‖ + ‖l₁ - l₀‖ := by
      rw [pair2_eq_inl2_add_inr2]
      exact (norm_add_le _ _).trans (add_le_add (norm_inl2_eq _ _ _).le (norm_inr2_eq _ _ _).le)
    linarith
  have hz₂₂_ball : pair2 (P.fixedPointSol l₂) l₂ ∈ Metric.ball (pair2 w₀ l₀) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, pair2_sub]
    have hsq : ‖pair2 (P.fixedPointSol l₂ - w₀) (l₂ - l₀)‖ ≤
        ‖P.fixedPointSol l₂ - w₀‖ + ‖l₂ - l₀‖ := by
      rw [pair2_eq_inl2_add_inr2]
      exact (norm_add_le _ _).trans (add_le_add (norm_inl2_eq _ _ _).le (norm_inr2_eq _ _ _).le)
    linarith
  have hΦ_diff : ‖P.phi (pair2 (P.fixedPointSol l₂) l₁) - P.fixedPointSol l₂‖ ≤
      (K : ℝ) * ‖l₁ - l₂‖ := by
    have h1 := hLip_ball.dist_le_mul (pair2 (P.fixedPointSol l₂) l₁) hz₁₂_ball
      (pair2 (P.fixedPointSol l₂) l₂) hz₂₂_ball
    rw [dist_eq_norm, dist_eq_norm, pair2_sub, sub_self, norm_pair2_zero_right,
      P.fixedPointSol_eq hl₂_O] at h1
    exact h1
  have hcontr : ‖P.phi (pair2 (P.fixedPointSol l₁) l₁) - P.phi (pair2 (P.fixedPointSol l₂) l₁)‖ ≤
      P.q * ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖ := by
    have h1 := (P.contractingWith_slice hl₁_O).2.dist_le_mul
      (P.fixedPointSol l₁) (P.fixedPointSol l₂)
    rw [dist_eq_norm, dist_eq_norm] at h1
    exact h1
  have htri : ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖ ≤
      P.q * ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖ + (K : ℝ) * ‖l₁ - l₂‖ := by
    calc ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖
        = ‖(P.phi (pair2 (P.fixedPointSol l₁) l₁) - P.phi (pair2 (P.fixedPointSol l₂) l₁)) +
            (P.phi (pair2 (P.fixedPointSol l₂) l₁) - P.fixedPointSol l₂)‖ := by
            rw [P.fixedPointSol_eq hl₁_O]; congr 1; abel
      _ ≤ ‖P.phi (pair2 (P.fixedPointSol l₁) l₁) - P.phi (pair2 (P.fixedPointSol l₂) l₁)‖ +
            ‖P.phi (pair2 (P.fixedPointSol l₂) l₁) - P.fixedPointSol l₂‖ := norm_add_le _ _
      _ ≤ P.q * ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖ + (K : ℝ) * ‖l₁ - l₂‖ :=
            add_le_add hcontr hΦ_diff
  have h1q_mul : (1 - P.q) * ‖P.fixedPointSol l₁ - P.fixedPointSol l₂‖ ≤
      (K : ℝ) * ‖l₁ - l₂‖ := by
    linarith
  exact ((le_div_iff₀' h1q_pos).mpr h1q_mul).trans_eq (mul_div_right_comm _ _ _)

private lemma continuousOn_pair2_fixedPointSol :
    ContinuousOn (fun l : Euc m ↦ pair2 (P.fixedPointSol l) l) P.openLambda := by
  have hw_cont : ContinuousOn P.fixedPointSol P.openLambda :=
    P.locallyLipschitzOn_fixedPointSol.continuousOn
  exact continuous_pair2.comp_continuousOn (hw_cont.prodMk continuousOn_id)

/-- Local boundedness of $\D{w}^{\fix}$ on $O_\Lambda$. -/
theorem locallyBoundedOn_fixConservativeDeriv :
    LocallyBoundedOn P.openLambda P.fixConservativeDeriv := by
  intro l₀ hl₀
  obtain ⟨δ₁, hδ₁_pos, C, hC⟩ := P.locallyBoundedOn_DPhi (pair2 (P.fixedPointSol l₀) l₀)
    (P.pair2_mem_domain hl₀)
  have hcont : ContinuousWithinAt (fun l : Euc m ↦ pair2 (P.fixedPointSol l) l) P.openLambda l₀ :=
    P.continuousOn_pair2_fixedPointSol l₀ hl₀
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hcont δ₁ hδ₁_pos
  have hC0 : 0 ≤ C := by
    obtain ⟨M, hM⟩ := P.nonempty_DPhi (P.fixedPointSol l₀) hl₀
    exact (norm_nonneg M).trans (hC (pair2 (P.fixedPointSol l₀) l₀)
      (P.pair2_mem_domain hl₀) (by simp [hδ₁_pos]) M hM)
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  refine ⟨δ₂, hδ₂_pos, C / (1 - P.q), fun l hl hdist X hX ↦ ?_⟩
  have hz_dist : dist (pair2 (P.fixedPointSol l) l) (pair2 (P.fixedPointSol l₀) l₀) < δ₁ :=
    hδ₂ hl hdist
  have hB₂_le : setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) ≤ C := by
    refine setSupNorm_le hC0 ?_
    rintro _ ⟨M, hM, rfl⟩
    exact (norm_block₂_le M).trans (hC (pair2 (P.fixedPointSol l) l)
      (P.pair2_mem_domain hl) hz_dist M hM)
  calc ‖X‖
      ≤ setSupNorm (P.fixConservativeDeriv l) :=
          norm_le_setSupNorm (P.isBounded_fixConservativeDeriv l) hX
    _ ≤ setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) / (1 - P.q) :=
          P.setSupNorm_fixConservativeDeriv_le hl
    _ ≤ C / (1 - P.q) := div_le_div_of_nonneg_right hB₂_le h1q_pos.le

private lemma excess_fixConservativeDeriv_le {l l₀ : Euc m} (hl : l ∈ P.openLambda)
    (hl₀ : l₀ ∈ P.openLambda) :
    excess (P.fixConservativeDeriv l) (P.fixConservativeDeriv l₀) ≤
      (1 - P.q)⁻¹ * (1 + setSupNorm (P.fixConservativeDeriv l₀)) *
        excess (P.DPhi (P.fixedPointSol l) l) (P.DPhi (P.fixedPointSol l₀) l₀) := by
  set F_l := P.fixConservativeDeriv l
  set F_l₀ := P.fixConservativeDeriv l₀
  set A_l := P.DPhi (P.fixedPointSol l) l
  set A_l₀ := P.DPhi (P.fixedPointSol l₀) l₀
  have htri : excess (affineSetMap A_l F_l) (affineSetMap A_l₀ F_l₀) ≤
      excess (affineSetMap A_l F_l) (affineSetMap A_l F_l₀) +
        excess (affineSetMap A_l F_l₀) (affineSetMap A_l₀ F_l₀) :=
    excess_triangle
      (isCompact_affineSetMap (P.isCompact_DPhi _ _) (P.isCompact_fixConservativeDeriv _)).isBounded
      (nonempty_affineSetMap (P.nonempty_DPhi _ hl) (P.nonempty_fixConservativeDeriv _))
      (isCompact_affineSetMap (P.isCompact_DPhi _ _) (P.isCompact_fixConservativeDeriv _)).isBounded
  have hleft : excess (affineSetMap A_l F_l) (affineSetMap A_l F_l₀) ≤ P.q * excess F_l F_l₀ :=
    (excess_affineSetMap_left_le (P.isBounded_DPhi _ _) (P.isBounded_fixConservativeDeriv _)
      (P.nonempty_fixConservativeDeriv _)).trans
      (mul_le_mul_of_nonneg_right (P.setSupNorm_DPhi₁_le _ hl) (excess_nonneg _ _))
  have hright : excess (affineSetMap A_l F_l₀) (affineSetMap A_l₀ F_l₀) ≤
      (1 + setSupNorm F_l₀) * excess A_l A_l₀ :=
    excess_affineSetMap_right_le (P.isBounded_DPhi _ _) (P.nonempty_DPhi _ hl₀)
      (P.isBounded_fixConservativeDeriv _)
  have hfix1 : affineSetMap A_l F_l = F_l := P.fixConservativeDeriv_eq_affineSetMap hl
  have hfix2 : affineSetMap A_l₀ F_l₀ = F_l₀ := P.fixConservativeDeriv_eq_affineSetMap hl₀
  rw [hfix1, hfix2] at htri
  rw [hfix1] at hleft
  rw [hfix2] at hright
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hmul : (1 - P.q) * excess F_l F_l₀ ≤ (1 + setSupNorm F_l₀) * excess A_l A_l₀ := by
    linarith
  calc excess F_l F_l₀
      = (1 - P.q)⁻¹ * ((1 - P.q) * excess F_l F_l₀) := by
          field_simp [h1q_pos.ne']
    _ ≤ (1 - P.q)⁻¹ * ((1 + setSupNorm F_l₀) * excess A_l A_l₀) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1q_pos.le)
    _ = (1 - P.q)⁻¹ * (1 + setSupNorm F_l₀) * excess A_l A_l₀ := by ring

/-- **Conservative derivative property of $\D{w}^{\fix}$**: $\D{w}^{\fix}$ is a conservative
derivative of $w$ on $O_\Lambda$. -/
theorem isConservativeDeriv_fixConservativeDeriv :
    IsConservativeDeriv P.openLambda P.fixedPointSol P.fixConservativeDeriv := by
  refine ⟨P.isOpen_O, P.locallyLipschitzOn_fixedPointSol, ?_,
    fun l _ ↦ ⟨P.nonempty_fixConservativeDeriv l, P.isCompact_fixConservativeDeriv l⟩, ?_⟩
  · rw [hasClosedGraphOn_iff_seq]
    intro l X l₀ X₀ hlO hl₀O hl hX hXlim
    have hMY : ∀ n : ℕ, ∃ M ∈ P.DPhi (P.fixedPointSol (l n)) (l n),
        ∃ Y ∈ P.fixConservativeDeriv (l n), X n = (block₁ M).comp Y + block₂ M := by
      intro n
      have hXn : X n ∈ affineSetMap (P.DPhi (P.fixedPointSol (l n)) (l n))
          (P.fixConservativeDeriv (l n)) :=
        (P.fixConservativeDeriv_eq_affineSetMap (hlO n)).symm ▸ hX n
      exact hXn
    choose M hM Y hY hX_eq using hMY
    obtain ⟨δ₁, hδ₁_pos, C₁, hC₁⟩ := P.locallyBoundedOn_DPhi (pair2 (P.fixedPointSol l₀) l₀)
      (P.pair2_mem_domain hl₀O)
    obtain ⟨δ₂, hδ₂_pos, C₂, hC₂⟩ := P.locallyBoundedOn_fixConservativeDeriv l₀ hl₀O
    have hz_lim : Tendsto (fun n ↦ pair2 (P.fixedPointSol (l n)) (l n)) atTop
        (𝓝 (pair2 (P.fixedPointSol l₀) l₀)) := by
      have hl_within : Tendsto l atTop (𝓝[P.openLambda] l₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hl, Filter.Eventually.of_forall hlO⟩
      exact (P.continuousOn_pair2_fixedPointSol l₀ hl₀O).tendsto.comp hl_within
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz_lim δ₁ hδ₁_pos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hl δ₂ hδ₂_pos
    set N : ℕ := max N₁ N₂
    have hM_bdd : ∀ k : ℕ,
        M (k + N) ∈ Metric.closedBall (0 : EucSum d m →L[ℝ] Euc d) C₁ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC₁ _ (P.pair2_mem_domain (hlO (k + N)))
        (hN₁ (k + N) ((le_max_left N₁ N₂).trans (Nat.le_add_left N k)))
        (M (k + N)) (hM (k + N))
    have hY_bdd : ∀ k : ℕ,
        Y (k + N) ∈ Metric.closedBall (0 : Euc m →L[ℝ] Euc d) C₂ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC₂ _ (hlO (k + N))
        (hN₂ (k + N) ((le_max_right N₁ N₂).trans (Nat.le_add_left N k)))
        (Y (k + N)) (hY (k + N))
    have hpair_bdd : ∀ k : ℕ, (M (k + N), Y (k + N)) ∈
        Metric.closedBall (0 : EucSum d m →L[ℝ] Euc d) C₁ ×ˢ
          Metric.closedBall (0 : Euc m →L[ℝ] Euc d) C₂ := fun k ↦
      ⟨hM_bdd k, hY_bdd k⟩
    obtain ⟨⟨M₀, Y₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      ((isCompact_closedBall (0 : EucSum d m →L[ℝ] Euc d) C₁).prod
        (isCompact_closedBall (0 : Euc m →L[ℝ] Euc d) C₂)).tendsto_subseq hpair_bdd
    have hidx : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
    have hM₀_mem : M₀ ∈ P.DPhi (P.fixedPointSol l₀) l₀ :=
      (hasClosedGraphOn_iff_seq.mp P.isConservativeDeriv_Phi.closedGraph)
        (fun k ↦ pair2 (P.fixedPointSol (l (φ k + N))) (l (φ k + N)))
        (fun k ↦ M (φ k + N))
        (pair2 (P.fixedPointSol l₀) l₀) M₀
        (fun k ↦ P.pair2_mem_domain (hlO (φ k + N))) (P.pair2_mem_domain hl₀O)
        (hz_lim.comp hidx) (fun k ↦ hM (φ k + N))
        (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    have hY₀_mem : Y₀ ∈ P.fixConservativeDeriv l₀ := by
      obtain ⟨R₀, hR₀_pos, hglolip⟩ := glolip_selectionDeriv P.L_nonneg P.isSelection
        P.hasFDerivAt P.lip_deriv (P.pair2_mem_domain hl₀O)
      set C_glolip : ℝ := P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
        (pair2 (P.fixedPointSol l₀) l₀) / R₀
      have hC_glolip_nonneg : 0 ≤ C_glolip :=
        add_nonneg P.L_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR₀_pos.le)
      have hexcess_DPhi_lim : Tendsto (fun k ↦
          excess (P.DPhi (P.fixedPointSol (l (φ k + N))) (l (φ k + N)))
            (P.DPhi (P.fixedPointSol l₀) l₀)) atTop (𝓝 0) := by
        have hzero : Tendsto (fun k ↦ C_glolip *
            ‖pair2 (P.fixedPointSol l₀) l₀ -
              pair2 (P.fixedPointSol (l (φ k + N))) (l (φ k + N))‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦
              ‖pair2 (P.fixedPointSol l₀) l₀ -
                pair2 (P.fixedPointSol (l (φ k + N))) (l (φ k + N))‖) atTop (𝓝 0) := by
            have h2 := tendsto_iff_dist_tendsto_zero.mp (hz_lim.comp hidx)
            refine h2.congr fun k ↦ ?_
            rw [Function.comp_apply, dist_comm, dist_eq_norm]
          simpa only [mul_zero] using h1.const_mul C_glolip
        refine squeeze_zero (fun _ ↦ excess_nonneg _ _) (fun k ↦ ?_) hzero
        have h1 := hglolip (pair2 (P.fixedPointSol (l (φ k + N))) (l (φ k + N)))
          (P.pair2_mem_domain (hlO (φ k + N)))
        rw [DPhi_def, DPhi_def]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        split_ifs
        · exact le_add_of_nonneg_right (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR₀_pos.le)
        · exact le_rfl
      have hexcess_fix_lim : Tendsto (fun k ↦
          excess (P.fixConservativeDeriv (l (φ k + N))) (P.fixConservativeDeriv l₀))
          atTop (𝓝 0) := by
        set K_fix : ℝ := (1 - P.q)⁻¹ * (1 + setSupNorm (P.fixConservativeDeriv l₀))
        have hK_fix_nonneg : 0 ≤ K_fix := mul_nonneg
          (inv_nonneg.mpr (sub_pos.mpr P.q_lt_one).le)
          (add_nonneg zero_le_one (setSupNorm_nonneg _))
        refine squeeze_zero (fun _ ↦ excess_nonneg _ _)
          (fun k ↦ P.excess_fixConservativeDeriv_le (hlO (φ k + N)) hl₀O) ?_
        simpa only [mul_zero] using hexcess_DPhi_lim.const_mul K_fix
      have hinf_lim : Tendsto (fun k ↦
          Metric.infDist (Y (φ k + N)) (P.fixConservativeDeriv l₀)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
          (fun k ↦ infDist_le_excess (P.isBounded_fixConservativeDeriv (l (φ k + N)))
            (hY (φ k + N)))
          hexcess_fix_lim
      have hinf_lim' : Tendsto (fun k ↦
          Metric.infDist (Y (φ k + N)) (P.fixConservativeDeriv l₀)) atTop
          (𝓝 (Metric.infDist Y₀ (P.fixConservativeDeriv l₀))) :=
        Metric.continuous_infDist_pt (P.fixConservativeDeriv l₀) |>.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hφ_lim)
      have hinf0 : Metric.infDist Y₀ (P.fixConservativeDeriv l₀) = 0 :=
        tendsto_nhds_unique hinf_lim' hinf_lim
      exact (P.isCompact_fixConservativeDeriv l₀).isClosed.mem_iff_infDist_zero
        (P.nonempty_fixConservativeDeriv l₀) |>.mpr hinf0
    have hcont : Continuous (fun p : (EucSum d m →L[ℝ] Euc d) × (Euc m →L[ℝ] Euc d) ↦
        (block₁ p.1).comp p.2 + block₂ p.1) := by
      refine Continuous.add ?_ (continuous_block₂.comp continuous_fst)
      exact (ContinuousLinearMap.compL ℝ (Euc m) (Euc d) (Euc d)).continuous₂.comp
        ((continuous_block₁.comp continuous_fst).prodMk continuous_snd)
    have hX₀_eq : X₀ = (block₁ M₀).comp Y₀ + block₂ M₀ :=
      tendsto_nhds_unique (hXlim.comp hidx)
        ((hcont.continuousAt.tendsto.comp hφ_lim).congr fun k ↦ (hX_eq (φ k + N)).symm)
    rw [← P.fixConservativeDeriv_eq_affineSetMap hl₀O, mem_affineSetMap_iff]
    exact ⟨M₀, hM₀_mem, Y₀, hY₀_mem, hX₀_eq⟩
  · intro γ hγ hγO
    have hγO' : MapsTo γ (uIcc (0 : ℝ) 1) P.openLambda := by
      rw [uIcc_of_le zero_le_one]
      exact hγO
    have hwγ : AbsolutelyContinuousOnInterval (P.fixedPointSol ∘ γ) 0 1 :=
      P.locallyLipschitzOn_fixedPointSol.comp_absolutelyContinuousOnInterval hγO' hγ
    have hinl_lip : LipschitzWith 1 (inl2 d m) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_inl2_eq, NNReal.coe_one, one_mul]
    have hinr_lip : LipschitzWith 1 (inr2 d m) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_inr2_eq, NNReal.coe_one, one_mul]
    let η : ℝ → EucSum d m := fun t ↦ pair2 (P.fixedPointSol (γ t)) (γ t)
    have hη_eq : η = (inl2 d m ∘ (P.fixedPointSol ∘ γ)) + (inr2 d m ∘ γ) := by
      ext t
      exact pair2_eq_inl2_add_inr2 (P.fixedPointSol (γ t)) (γ t)
    have hη : AbsolutelyContinuousOnInterval η 0 1 := by
      rw [hη_eq]
      exact (hinl_lip.comp_absolutelyContinuousOnInterval hwγ).add
        (hinr_lip.comp_absolutelyContinuousOnInterval hγ)
    have hηdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t ∈ P.domain := fun t ht ↦
      P.pair2_mem_domain (hγO t ht)
    have hae_γ : ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ γ t := by
      simpa only [uIcc_of_le zero_le_one] using
        hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hae_wγ : ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.Icc (0 : ℝ) 1 → DifferentiableAt ℝ (P.fixedPointSol ∘ γ) t := by
      simpa only [uIcc_of_le zero_le_one] using
        hwγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hae_Ioo : ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
      have hcount : ({0, 1} : Set ℝ).Countable :=
        Set.Countable.insert 0 (Set.countable_singleton 1)
      have hnull : MeasureTheory.volume ({0, 1} : Set ℝ) = 0 := hcount.measure_zero _
      have hae_not : ∀ᵐ t ∂MeasureTheory.volume, t ∉ ({0, 1} : Set ℝ) := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hnull
      filter_upwards [hae_not] with t ht htIcc
      refine ⟨lt_of_le_of_ne htIcc.1 (fun h ↦ ht (Or.inl h.symm)),
        lt_of_le_of_ne htIcc.2 (fun h ↦ ht (Or.inr h))⟩
    have hpath := P.isConservativeDeriv_Phi.pathDeriv η hη hηdom
    rw [ae_restrict_iff' measurableSet_Icc] at hpath ⊢
    filter_upwards [hae_γ, hae_wγ, hae_Ioo, hpath] with t htγ htwγ htIoo htpath htIcc
    have hdiff_γ : DifferentiableAt ℝ γ t := htγ htIcc
    have hdiff_wγ : DifferentiableAt ℝ (P.fixedPointSol ∘ γ) t := htwγ htIcc
    obtain ⟨z', hz', hMderiv⟩ := htpath htIcc
    set v : Euc m := deriv γ t
    set u : Euc d := deriv (P.fixedPointSol ∘ γ) t
    have hv : HasDerivAt γ v t := hdiff_γ.hasDerivAt
    have hu : HasDerivAt (P.fixedPointSol ∘ γ) u t := hdiff_wγ.hasDerivAt
    have hz'_eq : z' = pair2 u v := by
      have hlin : HasDerivAt η (pair2 u v) t := by
        rw [hη_eq, pair2_eq_inl2_add_inr2 u v]
        exact ((inl2 d m).hasFDerivAt.comp_hasDerivAt t hu).add
          ((inr2 d m).hasFDerivAt.comp_hasDerivAt t hv)
      exact hz'.unique hlin
    subst hz'_eq
    have hev_eq : (P.phi ∘ η) =ᶠ[𝓝 t] (P.fixedPointSol ∘ γ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (htIoo htIcc)] with s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      dsimp only [Function.comp_apply, η]
      exact P.fixedPointSol_eq (hγO s hsIcc)
    have hM_eq_u : ∀ M ∈ P.DPhi (P.fixedPointSol (γ t)) (γ t),
        (block₁ M) u + (block₂ M) v = u := by
      intro M hM
      have h1 : HasDerivAt (P.phi ∘ η) (M (pair2 u v)) t := hMderiv M hM
      have h2 : HasDerivAt (P.phi ∘ η) u t := hu.congr_of_eventuallyEq hev_eq
      have h3 : M (pair2 u v) = u := h1.unique h2
      rw [← blockJoin_block₁_block₂ M, blockJoin_apply] at h3
      exact h3
    set S_X : Set ℝ := (fun X : Euc m →L[ℝ] Euc d ↦ ‖X v - u‖) '' P.fixConservativeDeriv (γ t)
    set δ : ℝ := sSup S_X
    have hS_ne : S_X.Nonempty := (P.nonempty_fixConservativeDeriv (γ t)).image _
    have hcont_norm : Continuous (fun X : Euc m →L[ℝ] Euc d ↦ ‖X v - u‖) :=
      ((ContinuousLinearMap.apply ℝ (Euc d) v).continuous.sub continuous_const).norm
    have hS_compact : IsCompact S_X := (P.isCompact_fixConservativeDeriv (γ t)).image hcont_norm
    have hS_bdd : BddAbove S_X := hS_compact.bddAbove
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ, S_X]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨_, _, rfl⟩
      exact norm_nonneg _
    have hδ_le : δ ≤ P.q * δ := by
      refine Real.sSup_le ?_ (mul_nonneg P.q_nonneg hδ0)
      rintro _ ⟨X, hX, rfl⟩
      have hX_aff : X ∈ affineSetMap (P.DPhi (P.fixedPointSol (γ t)) (γ t))
          (P.fixConservativeDeriv (γ t)) :=
        (P.fixConservativeDeriv_eq_affineSetMap (hγO t htIcc)).symm ▸ hX
      obtain ⟨M, hM, X', hX', rfl⟩ := hX_aff
      have hsub_eq : ((block₁ M).comp X' + block₂ M) v - u = (block₁ M) (X' v - u) := by
        calc ((block₁ M).comp X' + block₂ M) v - u
            = (block₁ M) (X' v) + (block₂ M) v - ((block₁ M) u + (block₂ M) v) := by
                rw [hM_eq_u M hM]; simp
          _ = (block₁ M) (X' v) - (block₁ M) u := by abel
          _ = (block₁ M) (X' v - u) := (map_sub (block₁ M) (X' v) u).symm
      dsimp only
      rw [hsub_eq]
      calc ‖(block₁ M) (X' v - u)‖
          ≤ ‖block₁ M‖ * ‖X' v - u‖ := (block₁ M).le_opNorm _
        _ ≤ P.q * δ :=
            mul_le_mul (P.norm_block₁_le_of_mem_DPhi (hγO t htIcc) hM)
              (le_csSup hS_bdd (mem_image_of_mem _ hX')) (norm_nonneg _) P.q_nonneg
    have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
    have hδ_zero : δ = 0 := by nlinarith
    refine ⟨v, hv, fun X hX ↦ ?_⟩
    have hXv_le : ‖X v - u‖ ≤ 0 := hδ_zero ▸ le_csSup hS_bdd (mem_image_of_mem _ hX)
    have hXv_eq : X v = u := sub_eq_zero.mp (norm_le_zero_iff.mp hXv_le)
    rw [hXv_eq]
    exact hu

/-- **Conservative derivative property of $\D{w}^{\imp}$**: $\D{w}^{\imp}$ is a conservative
derivative of $w$ on $O_\Lambda$. -/
theorem isConservativeDeriv_impConservativeDeriv :
    IsConservativeDeriv P.openLambda P.fixedPointSol P.impConservativeDeriv := by
  refine ⟨P.isOpen_O, P.locallyLipschitzOn_fixedPointSol, ?_,
    fun l hl ↦ ⟨P.nonempty_impConservativeDeriv hl, P.isCompact_impConservativeDeriv hl⟩, ?_⟩
  · rw [hasClosedGraphOn_iff_seq]
    intro l X l₀ X₀ hlO hl₀O hl hX hXlim
    have hM_ex : ∀ n : ℕ, ∃ M ∈ P.DPhi (P.fixedPointSol (l n)) (l n),
        X n = (linv (1 - block₁ M)).comp (block₂ M) := fun n ↦ hX n
    choose M hM hX_eq using hM_ex
    obtain ⟨δ₁, hδ₁_pos, C₁, hC₁⟩ := P.locallyBoundedOn_DPhi (pair2 (P.fixedPointSol l₀) l₀)
      (P.pair2_mem_domain hl₀O)
    have hz_lim : Tendsto (fun n ↦ pair2 (P.fixedPointSol (l n)) (l n)) atTop
        (𝓝 (pair2 (P.fixedPointSol l₀) l₀)) := by
      have hl_within : Tendsto l atTop (𝓝[P.openLambda] l₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hl, Filter.Eventually.of_forall hlO⟩
      exact (P.continuousOn_pair2_fixedPointSol l₀ hl₀O).tendsto.comp hl_within
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim δ₁ hδ₁_pos
    have hM_bdd : ∀ k : ℕ,
        M (k + N) ∈ Metric.closedBall (0 : EucSum d m →L[ℝ] Euc d) C₁ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC₁ _ (P.pair2_mem_domain (hlO (k + N))) (hN (k + N) (Nat.le_add_left N k))
        (M (k + N)) (hM (k + N))
    obtain ⟨M₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EucSum d m →L[ℝ] Euc d) C₁).tendsto_subseq hM_bdd
    have hidx : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
    have hM₀_mem : M₀ ∈ P.DPhi (P.fixedPointSol l₀) l₀ :=
      (hasClosedGraphOn_iff_seq.mp P.isConservativeDeriv_Phi.closedGraph)
        (fun k ↦ pair2 (P.fixedPointSol (l (φ k + N))) (l (φ k + N)))
        (fun k ↦ M (φ k + N))
        (pair2 (P.fixedPointSol l₀) l₀) M₀
        (fun k ↦ P.pair2_mem_domain (hlO (φ k + N))) (P.pair2_mem_domain hl₀O)
        (hz_lim.comp hidx) (fun k ↦ hM (φ k + N)) hφ_lim
    have hB₀_unit : IsUnit (1 - block₁ M₀) :=
      isUnit_one_sub_of_norm_lt_one (block₁ M₀)
        ((P.norm_block₁_le_of_mem_DPhi hl₀O hM₀_mem).trans_lt P.q_lt_one)
    have hlinv_lim : Tendsto (fun k ↦ linv (1 - block₁ (M (φ k + N)))) atTop
        (𝓝 (linv (1 - block₁ M₀))) := by
      have hb1_lim : Tendsto (fun k ↦ block₁ (M (φ k + N))) atTop (𝓝 (block₁ M₀)) :=
        continuous_block₁.continuousAt.tendsto.comp hφ_lim
      have hdiff_lim : Tendsto (fun k ↦
          (1 - P.q)⁻¹ * ‖block₁ (M (φ k + N)) - block₁ M₀‖ * (1 - P.q)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ‖block₁ (M (φ k + N)) - block₁ M₀‖) atTop (𝓝 0) := by
          simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hb1_lim
        simpa only [mul_zero, zero_mul] using (h1.const_mul (1 - P.q)⁻¹).mul_const (1 - P.q)⁻¹
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hdiff_lim
      rw [dist_eq_norm]
      have hBk_unit : IsUnit (1 - block₁ (M (φ k + N))) :=
        isUnit_one_sub_of_norm_lt_one (block₁ (M (φ k + N)))
          ((P.norm_block₁_le_of_mem_DPhi (hlO (φ k + N)) (hM (φ k + N))).trans_lt P.q_lt_one)
      rw [linv_sub_linv hBk_unit hB₀_unit]
      have hsub1 : (1 - block₁ M₀) - (1 - block₁ (M (φ k + N))) =
          block₁ (M (φ k + N)) - block₁ M₀ := by abel
      rw [hsub1]
      have hnk : ‖linv (1 - block₁ (M (φ k + N)))‖ ≤ (1 - P.q)⁻¹ :=
        norm_linv_one_sub_le (block₁ (M (φ k + N)))
          (P.norm_block₁_le_of_mem_DPhi (hlO (φ k + N)) (hM (φ k + N))) P.q_lt_one
      have hn₀ : ‖linv (1 - block₁ M₀)‖ ≤ (1 - P.q)⁻¹ :=
        norm_linv_one_sub_le (block₁ M₀)
          (P.norm_block₁_le_of_mem_DPhi hl₀O hM₀_mem) P.q_lt_one
      have h1q0 : 0 ≤ (1 - P.q)⁻¹ := inv_nonneg.mpr (sub_pos.mpr P.q_lt_one).le
      calc ‖linv (1 - block₁ (M (φ k + N))) *
              (block₁ (M (φ k + N)) - block₁ M₀) * linv (1 - block₁ M₀)‖
          ≤ ‖linv (1 - block₁ (M (φ k + N))) *
              (block₁ (M (φ k + N)) - block₁ M₀)‖ * ‖linv (1 - block₁ M₀)‖ :=
              norm_mul_le _ _
        _ ≤ (‖linv (1 - block₁ (M (φ k + N)))‖ *
              ‖block₁ (M (φ k + N)) - block₁ M₀‖) * ‖linv (1 - block₁ M₀)‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((1 - P.q)⁻¹ * ‖block₁ (M (φ k + N)) - block₁ M₀‖) * (1 - P.q)⁻¹ :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right hnk (norm_nonneg _)) hn₀ (norm_nonneg _)
                (mul_nonneg h1q0 (norm_nonneg _))
    have hb2_lim : Tendsto (fun k ↦ block₂ (M (φ k + N))) atTop (𝓝 (block₂ M₀)) :=
      continuous_block₂.continuousAt.tendsto.comp hφ_lim
    have hcomp_lim : Tendsto (fun k ↦
        (linv (1 - block₁ (M (φ k + N)))).comp (block₂ (M (φ k + N)))) atTop
        (𝓝 ((linv (1 - block₁ M₀)).comp (block₂ M₀))) := by
      have h1 := ((ContinuousLinearMap.compL ℝ (Euc m) (Euc d) (Euc d)).continuous₂.tendsto
        (linv (1 - block₁ M₀), block₂ M₀)).comp
        ((hlinv_lim.prodMk hb2_lim).mono_right nhds_prod_eq.ge)
      exact h1.congr fun _ ↦ rfl
    have hX₀_eq : X₀ = (linv (1 - block₁ M₀)).comp (block₂ M₀) :=
      tendsto_nhds_unique (hXlim.comp hidx) (hcomp_lim.congr fun k ↦ (hX_eq (φ k + N)).symm)
    exact ⟨M₀, hM₀_mem, hX₀_eq⟩
  · intro γ hγ hγO
    have hpath := P.isConservativeDeriv_fixConservativeDeriv.pathDeriv γ hγ hγO
    rw [ae_restrict_iff' measurableSet_Icc] at hpath ⊢
    filter_upwards [hpath] with t ht htIcc
    obtain ⟨v, hv, hVderiv⟩ := ht htIcc
    exact ⟨v, hv, fun X hX ↦
      hVderiv X (P.impConservativeDeriv_subset_fixConservativeDeriv (hγO t htIcc) hX)⟩

end AssLipsel

/-! ### Finite-Sum Structure (`rm:sumphi`) -/

/-- **Remark `rm:sumphi`**: If $\Phi = \sum_{i=1}^n \Phi^{(i)}$ where each $\Phi^{(i)}$ is a
continuous selection on an open set $U$ of $L_i$-Lipschitz smooth mappings $\Phi^{(i)}_1, \dots,
\Phi^{(i)}_{r_i}$, then $\D{\Phi}(z) := \sum_{i=1}^n \D{\Phi^{(i)}}^s(z)$ is a conservative
derivative of $\Phi$ on $U$ and satisfies the global piecewise Lipschitz excess bound of Lemma
`lm:glolip` with $L = \sum_{i=1}^n L_i$ and jump constant $\sum_{i=1}^n M_z^{(i)}$. -/
theorem sumSelection_isConservativeDeriv_and_glolip {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} {r : Fin n → ℕ} {U : Set E} (hUo : IsOpen U)
    {Φ_seq : (i : Fin n) → Fin (r i) → E → F}
    {Φ'_seq : (i : Fin n) → Fin (r i) → E → (E →L[ℝ] F)}
    {Φ_comp : Fin n → E → F} {L_comp : Fin n → ℝ}
    (hL : ∀ i : Fin n, 0 ≤ L_comp i)
    (hSel : ∀ i : Fin n, IsContinuousSelection U (Φ_seq i) (Φ_comp i))
    (hF' : ∀ (i : Fin n) (j : Fin (r i)), ∀ x ∈ U,
      HasFDerivAt (Φ_seq i j) (Φ'_seq i j x) x)
    (hLip : ∀ (i : Fin n) (j : Fin (r i)), ∀ x ∈ U, ∀ y ∈ U,
      ‖Φ'_seq i j x - Φ'_seq i j y‖ ≤ L_comp i * ‖x - y‖) :
    IsConservativeDeriv U (fun x ↦ ∑ i : Fin n, Φ_comp i x)
      (fun x ↦ sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x)) ∧
    ∀ x ∈ U, ∃ R_x > 0, ∀ x' ∈ U,
      excess (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x'))
        (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x)) ≤
        (if ‖x - x'‖ ≤ R_x then ∑ i : Fin n, L_comp i
          else (∑ i : Fin n, L_comp i) +
            (∑ i : Fin n, localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) / R_x) *
          ‖x - x'‖ := by
  classical
  have hF'c : ∀ (i : Fin n) (j : Fin (r i)), ContinuousOn (Φ'_seq i j) U := fun i j ↦
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L_comp i, hL i⟩) fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLip i j y₁ hy₁ y₂ hy₂).continuousOn
  refine ⟨?_, ?_⟩
  · refine isConservativeDeriv_sum hUo ?_ ?_
    · intro i
      exact isConservativeDeriv_selectionDeriv hUo (hSel i) (hF' i) (hF'c i)
    · intro i
      exact locallyBoundedOn_selectionDeriv hUo (hF'c i)
  · intro x hx
    have hi_glolip : ∀ i : Fin n, ∃ R_i > 0, ∀ x' ∈ U,
        excess (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x')
          (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) ≤
          (if ‖x - x'‖ ≤ R_i then L_comp i
            else L_comp i + localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x / R_i) *
            ‖x - x'‖ :=
      fun i ↦ glolip_selectionDeriv (hL i) (hSel i) (hF' i) (hLip i) hx
    choose R_i hR_pos hR_bound using hi_glolip
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨1, zero_lt_one, fun x' _ ↦ ?_⟩
      simp [sumSet_zero]
    · have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      set R_x : ℝ := Finset.univ.inf' huniv_ne R_i
      have hRx_pos : 0 < R_x :=
        (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hR_pos i
      refine ⟨R_x, hRx_pos, fun x' hx' ↦ ?_⟩
      have hex_sum : excess
          (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x'))
          (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x)) ≤
          ∑ i : Fin n, excess (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x')
            (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) :=
        excess_sumSet_le
          (fun i ↦ (isCompact_selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x').isBounded)
          (fun i ↦ nonempty_selectionDeriv (Φ'_seq i) (hSel i) hx)
      by_cases hle : ‖x - x'‖ ≤ R_x
      · rw [ite_eq_left hle]
        have hle_i : ∀ i : Fin n, ‖x - x'‖ ≤ R_i i := fun i ↦
          hle.trans (Finset.inf'_le R_i (Finset.mem_univ i))
        calc excess
              (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x'))
              (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x))
            ≤ ∑ i : Fin n, excess (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x')
                (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) := hex_sum
          _ ≤ ∑ i : Fin n, L_comp i * ‖x - x'‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 := hR_bound i x' hx'
              rw [ite_eq_left (hle_i i)] at h1
              exact h1
          _ = (∑ i : Fin n, L_comp i) * ‖x - x'‖ := (Finset.sum_mul Finset.univ L_comp _).symm
      · rw [ite_eq_right hle]
        have hscale_i : ∀ i : Fin n,
            excess (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x')
              (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) ≤
              (L_comp i + localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x / R_x) *
                ‖x - x'‖ := by
          intro i
          have h1 := hR_bound i x' hx'
          have hMi0 : 0 ≤ localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x :=
            localJumpConstant_nonneg _ _ _ _
          have hRx_le_Ri : R_x ≤ R_i i := Finset.inf'_le R_i (Finset.mem_univ i)
          by_cases hle_i : ‖x - x'‖ ≤ R_i i
          · rw [ite_eq_left hle_i] at h1
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact le_add_of_nonneg_right (div_nonneg hMi0 hRx_pos.le)
          · rw [ite_eq_right hle_i] at h1
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact add_le_add le_rfl (div_le_div_of_nonneg_left hMi0 hRx_pos hRx_le_Ri)
        calc excess
              (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x'))
              (sumSet (fun i : Fin n ↦ selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x))
            ≤ ∑ i : Fin n, excess (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x')
                (selectionDeriv (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) := hex_sum
          _ ≤ ∑ i : Fin n,
                (L_comp i + localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x / R_x) *
                  ‖x - x'‖ := Finset.sum_le_sum fun i _ ↦ hscale_i i
          _ = ((∑ i : Fin n, L_comp i) +
                (∑ i : Fin n, localJumpConstant (Φ_seq i) (Φ'_seq i) (Φ_comp i) x) / R_x) *
                ‖x - x'‖ := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div]

end Papers.arxiv_2403_11687
