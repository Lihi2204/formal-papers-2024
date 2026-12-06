module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Arnott, Dimitri Papaioannou, Kieran
   McDowall, Phalgun Lolur, Bambordé Baldé, "Reverse Map Projections as Equivariant Quantum
   Embeddings", arXiv:2407.19906 (v1), https://arxiv.org/abs/2407.19906. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_19906.Equivariance

/-!
# Cartographic Specializations, $\mathbb{Z}_2$ Qubit Symmetry, and Source Discrepancy Witnesses

This module formalizes the four named cartographic embeddings and the $\mathbb{Z}_2$ horizontal
pixel-flip symmetry model from Sections 3 and 6 of Max Arnott et al., *Reverse Map Projections as
Equivariant Quantum Embeddings* (`arXiv:2407.19906v1`), together with concrete Lean counterexamples
verifying the source discrepancies documented in `README.md#formalization-notes`:

1. Named cartographic parameters and reverse map projections (`gnomonicParam`, `stereographicParam`,
   `twilightParam`, `orthographicParam`, `reverseGnomonic`, `reverseStereographic`,
   `reverseTwilight`, `reverseOrthographic`), their range characterizations (`projRange_gnomonic`,
   `projRange_stereographic`, `projRange_orthographic`, `twilight_real_lt_neg_one`), and their
   equivariance corollaries.
2. The $8$-qubit horizontal-flip unitary operator $U_{\mathrm{flip}} = X_0 X_1 X_2 X_3$ on
   `QuantumInformation.QubitSpace 8` (`qubitHorizFlipCLM`, `qubitHorizFlipRep`) and proof that
   single-qubit $R_X(\theta)$ rotations on the first four qubits commute with $U_{\mathrm{flip}}$
   and are fixed points of the twirling operator (`rxGateCLM8`,
   `rxGate_isEquivariant_qubitHorizFlip`, `twirlingOp_rxGate_eq_self`).
3. Concrete counterexamples on genuine Euclidean carriers satisfying all standing paper
   assumptions (`counterexample_defnPWp_not_central`, `counterexample_mapProj_not_linear`,
   `counterexample_firstcoordinate_B_formula`, `counterexample_firstcoordinate_B_formula_pos_disc`,
   `counterexample_firstcoordinate_negInfty_outside`).

## Main declarations

- `Papers.arxiv_2407_19906.gnomonicParam`, `Papers.arxiv_2407_19906.stereographicParam`,
  `Papers.arxiv_2407_19906.twilightParam`, `Papers.arxiv_2407_19906.orthographicParam`:
  the four named projection parameters $\alpha \in \{0, -1, -1 - \sqrt{2}/2, -\infty\}$.
- `Papers.arxiv_2407_19906.reverseGnomonic`, `Papers.arxiv_2407_19906.reverseStereographic`,
  `Papers.arxiv_2407_19906.reverseTwilight`, `Papers.arxiv_2407_19906.reverseOrthographic`:
  the four named reverse map projection embeddings and their equivariance theorems.
- `Papers.arxiv_2407_19906.qubitHorizFlipRep`, `Papers.arxiv_2407_19906.rxGateCLM8`,
  `Papers.arxiv_2407_19906.twirlingOp_rxGate_eq_self`: the $\mathbb{Z}_2$ horizontal-flip
  unitary representation on $8$ qubits and equivariance of $R_X(\theta)$ gates on the first four
  qubits.
- `Papers.arxiv_2407_19906.counterexample_defnPWp_not_central`,
  `Papers.arxiv_2407_19906.counterexample_mapProj_not_linear`,
  `Papers.arxiv_2407_19906.counterexample_firstcoordinate_B_formula`,
  `Papers.arxiv_2407_19906.counterexample_firstcoordinate_B_formula_pos_disc`,
  `Papers.arxiv_2407_19906.counterexample_firstcoordinate_negInfty_outside`: concrete witnesses
  for the compiled source discrepancies recorded in `README.md#formalization-notes`.

## Source correspondence

- `main.tex` (`arXiv:2407.19906v1`):
  - Section 3 & Section 6.1 (`main.tex:523-525`): `gnomonicParam`,
    `stereographicParam`, `twilightParam`, `orthographicParam`, `reverseGnomonic`,
    `reverseStereographic`, `reverseTwilight`, `reverseOrthographic`.
  - Section 6.3 (`Equivariant Model`, `main.tex:579-605`): `qubitHorizFlipCLM`,
    `qubitHorizFlipRep`, `rxGateCLM8`, `rxGate_isEquivariant_qubitHorizFlip`,
    `twirlingOp_rxGate_eq_self`.
  - `README.md#formalization-notes`: `counterexample_defnPWp_not_central`,
    `counterexample_mapProj_not_linear`, `counterexample_firstcoordinate_B_formula`,
    `counterexample_firstcoordinate_B_formula_pos_disc`,
    `counterexample_firstcoordinate_negInfty_outside`.
-/

public section

namespace Papers.arxiv_2407_19906

open scoped InnerProductSpace

section NamedCartographicEmbeddings

/-- Gnomonic projection parameter $\alpha = 0$. -/
@[expose] def gnomonicParam : WithBot ℝ :=
  ((0 : ℝ) : WithBot ℝ)

/-- Proof that `gnomonicParam < (1 : ℝ)`. -/
lemma gnomonicParam_lt_one : gnomonicParam < (1 : ℝ) :=
  WithBot.coe_lt_coe.mpr zero_lt_one

/-- Stereographic projection parameter $\alpha = -1$. -/
@[expose] def stereographicParam : WithBot ℝ :=
  ((-1 : ℝ) : WithBot ℝ)

/-- Proof that `stereographicParam < (1 : ℝ)`. -/
lemma stereographicParam_lt_one : stereographicParam < (1 : ℝ) :=
  WithBot.coe_lt_coe.mpr (by norm_num)

/-- Twilight projection parameter $\alpha = -1 - \frac{\sqrt{2}}{2}$. -/
@[expose] noncomputable def twilightParam : WithBot ℝ :=
  ((-1 - Real.sqrt 2 / 2 : ℝ) : WithBot ℝ)

/-- Proof that `-1 - Real.sqrt 2 / 2 < -1`. -/
lemma twilight_real_lt_neg_one : -1 - Real.sqrt 2 / 2 < -1 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith

/-- Proof that `twilightParam < (1 : ℝ)`. -/
lemma twilightParam_lt_one : twilightParam < (1 : ℝ) :=
  WithBot.coe_lt_coe.mpr (by linarith [twilight_real_lt_neg_one])

/-- Orthographic projection parameter $\alpha = -\infty$. -/
@[expose] def orthographicParam : WithBot ℝ :=
  ⊥

/-- Proof that `orthographicParam < (1 : ℝ)`. -/
lemma orthographicParam_lt_one : orthographicParam < (1 : ℝ) :=
  WithBot.bot_lt_coe 1

/-- Reverse gnomonic embedding $E_0 : \mathbb{R}^n \to \mathbb{R}^{n+1}$ (Section 6.1). -/
@[expose] noncomputable def reverseGnomonic {n : ℕ} :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  reverseMapProj gnomonicParam gnomonicParam_lt_one

/-- Reverse stereographic embedding $E_{-1} : \mathbb{R}^n \to \mathbb{R}^{n+1}$ (Section 6.1). -/
@[expose] noncomputable def reverseStereographic {n : ℕ} :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  reverseMapProj stereographicParam stereographicParam_lt_one

/-- Reverse twilight embedding $E_{-1 - \sqrt{2}/2} : \mathbb{R}^n \to \mathbb{R}^{n+1}$
(Section 6.1). -/
@[expose] noncomputable def reverseTwilight {n : ℕ} :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  reverseMapProj twilightParam twilightParam_lt_one

/-- Reverse orthographic embedding $E_{-\infty} : \mathbb{R}^n \to \mathbb{R}^{n+1}$
(Section 6.1). -/
@[expose] noncomputable def reverseOrthographic {n : ℕ} :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  reverseMapProj orthographicParam orthographicParam_lt_one

/-- For gnomonic projection ($\alpha = 0$), $R_0 = \mathbb{R}^n$ (`Set.univ`). -/
lemma projRange_gnomonic (n : ℕ) : projRange n gnomonicParam = Set.univ := by
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_projRange_of_neg_one_le (by norm_num [gnomonicParam])⟩

/-- For stereographic projection ($\alpha = -1$), $R_{-1} = \mathbb{R}^n$ (`Set.univ`). -/
lemma projRange_stereographic (n : ℕ) : projRange n stereographicParam = Set.univ := by
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_projRange_of_neg_one_le (by norm_num [stereographicParam])⟩

/-- For orthographic projection ($\alpha = -\infty$), $R_{-\infty} = B_{\mathbb{R}^n}$. -/
lemma projRange_orthographic (n : ℕ) :
    projRange n orthographicParam = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  rfl

/-- Equivariance of the four named cartographic embeddings with respect to any unitary
representation $\rho$ of a group $G$ on $\mathbb{R}^n$. -/
theorem namedReverseMapProj_isEquivariant {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    IsEquivariant
        (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
        (fun g z ↦ (snocUnitaryRep ρ g :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
        reverseGnomonic ∧
      IsEquivariant
        (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
        (fun g z ↦ (snocUnitaryRep ρ g :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
        reverseStereographic ∧
      IsEquivariant
        (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
        (fun g z ↦ (snocUnitaryRep ρ g :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
        reverseTwilight ∧
      IsEquivariant
        (fun g x ↦ (ρ g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x)
        (fun g z ↦ (snocUnitaryRep ρ g :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) z)
        reverseOrthographic :=
  ⟨reverseMapProj_isEquivariant ρ gnomonicParam gnomonicParam_lt_one,
   reverseMapProj_isEquivariant ρ stereographicParam stereographicParam_lt_one,
   reverseMapProj_isEquivariant ρ twilightParam twilightParam_lt_one,
   reverseMapProj_isEquivariant ρ orthographicParam orthographicParam_lt_one⟩

end NamedCartographicEmbeddings

section QubitHorizontalFlipSymmetry

/-- Horizontal pixel-flip permutation on $8$-qubit computational basis strings
`Fin 8 → Bool` flipping the first four qubits $0, 1, 2, 3$ (Section 6.3). -/
@[expose] def horizFlipBits (b : Fin 8 → Bool) : Fin 8 → Bool :=
  QuantumInformation.bitFlip 0
    (QuantumInformation.bitFlip 1
      (QuantumInformation.bitFlip 2
        (QuantumInformation.bitFlip 3 b)))

/-- `horizFlipBits` is involutive. -/
lemma horizFlipBits_involutive : Function.Involutive horizFlipBits := by
  intro b
  ext i
  fin_cases i <;> simp [horizFlipBits, QuantumInformation.bitFlip_apply]

/-- `horizFlipBits` commutes with flipping qubit $j$ for every $j : \mathrm{Fin}\;8$. -/
lemma horizFlipBits_bitFlip_comm (j : Fin 8) (b : Fin 8 → Bool) :
    horizFlipBits (QuantumInformation.bitFlip j b) =
      QuantumInformation.bitFlip j (horizFlipBits b) := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [horizFlipBits, QuantumInformation.bitFlip_apply]

/-- The $8$-qubit horizontal-flip operator $X_0 X_1 X_2 X_3$ as a bounded linear operator on
`QuantumInformation.QubitSpace 8`. -/
@[expose] noncomputable def qubitHorizFlipCLM :
    QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun b ↦ ψ.ofLp (horizFlipBits b))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun ψ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg ψ),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ b : Fin 8 → Bool, ‖ψ.ofLp (horizFlipBits b)‖ ^ 2) =
          ∑ b : Fin 8 → Bool, ‖ψ.ofLp b‖ ^ 2 :=
        Equiv.sum_comp horizFlipBits_involutive.toPerm (fun b ↦ ‖ψ.ofLp b‖ ^ 2)
      exact le_of_eq hsum)

/-- Evaluation of `qubitHorizFlipCLM`. -/
@[simp]
lemma qubitHorizFlipCLM_apply (ψ : QuantumInformation.QubitSpace 8) (b : Fin 8 → Bool) :
    (qubitHorizFlipCLM ψ).ofLp b = ψ.ofLp (horizFlipBits b) :=
  rfl

/-- `qubitHorizFlipCLM` is involutive: $U_{\mathrm{flip}}^2 = I$. -/
lemma qubitHorizFlipCLM_mul_self : qubitHorizFlipCLM * qubitHorizFlipCLM = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
  simp [horizFlipBits_involutive b]

/-- `qubitHorizFlipCLM` is self-adjoint: $U_{\mathrm{flip}}^* = U_{\mathrm{flip}}$. -/
lemma qubitHorizFlipCLM_adjoint : qubitHorizFlipCLM.adjoint = qubitHorizFlipCLM := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff qubitHorizFlipCLM qubitHorizFlipCLM).mpr ?_)
  intro ψ φ
  simp only [PiLp.inner_apply, qubitHorizFlipCLM_apply]
  refine (Equiv.sum_comp horizFlipBits_involutive.toPerm
    (fun b ↦ inner ℂ (ψ.ofLp (horizFlipBits b)) (φ.ofLp b))).symm.trans ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Function.Involutive.coe_toPerm]
  rw [horizFlipBits_involutive b]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

/-- The $\mathbb{Z}_2$ unitary representation $\phi : \mathrm{Multiplicative}\;(\mathrm{ZMod}\;2)
\to \mathcal{U}(\mathcal{H}_8)$ sending $0 \mapsto I$ and $1 \mapsto X_0 X_1 X_2 X_3$
(Section 6.3). -/
@[expose] noncomputable def qubitHorizFlipRep :
    Multiplicative (ZMod 2) →*
      unitary (QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8) where
  toFun g :=
    if g = 1 then
      1
    else
      ⟨qubitHorizFlipCLM, by
        rw [Unitary.mem_iff]
        change qubitHorizFlipCLM.adjoint * qubitHorizFlipCLM = 1 ∧
          qubitHorizFlipCLM * qubitHorizFlipCLM.adjoint = 1
        rw [qubitHorizFlipCLM_adjoint, qubitHorizFlipCLM_mul_self]
        exact ⟨rfl, rfl⟩⟩
  map_one' := by
    simp
  map_mul' a b := by
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨vb, rfl⟩ := Multiplicative.ofAdd.surjective b
    rcases zmod2_eq_zero_or_one va with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one vb with rfl | rfl
    · rfl
    · rfl
    · rfl
    · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      simp only [h11, ↓reduceIte, h1]
      ext1
      exact qubitHorizFlipCLM_mul_self.symm

/-- Evaluation of `qubitHorizFlipRep` at $1 = \mathrm{ofAdd}\;0$. -/
@[simp]
lemma qubitHorizFlipRep_one :
    (qubitHorizFlipRep 1 :
      QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8) = 1 :=
  rfl

/-- Evaluation of `qubitHorizFlipRep` at $\mathrm{ofAdd}\;1$. -/
@[simp]
lemma qubitHorizFlipRep_ofAdd_one :
    (qubitHorizFlipRep (Multiplicative.ofAdd (1 : ZMod 2)) :
      QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8) =
      qubitHorizFlipCLM :=
  rfl

/-- Single-qubit Pauli-$X_j$ bounded operator on `QuantumInformation.QubitSpace 8`. -/
@[expose] noncomputable def pauliXCLM8 (j : Fin 8) :
    QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8 :=
  LinearMap.mkContinuous
    (QuantumInformation.pauliXOp j)
    1
    (fun ψ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg ψ),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ b : Fin 8 → Bool, ‖ψ.ofLp (QuantumInformation.bitFlip j b)‖ ^ 2) =
          ∑ b : Fin 8 → Bool, ‖ψ.ofLp b‖ ^ 2 :=
        Equiv.sum_comp (QuantumInformation.bitFlipEquiv j) (fun b ↦ ‖ψ.ofLp b‖ ^ 2)
      exact le_of_eq hsum)

/-- Evaluation of `pauliXCLM8`. -/
@[simp]
lemma pauliXCLM8_apply (j : Fin 8) (ψ : QuantumInformation.QubitSpace 8) (b : Fin 8 → Bool) :
    (pauliXCLM8 j ψ).ofLp b = ψ.ofLp (QuantumInformation.bitFlip j b) :=
  rfl

/-- Single-qubit $R_X(\theta) = \cos(\theta/2) I - i \sin(\theta/2) X_j$ gate on qubit $j$
(Section 6.3, Figure `fig:equiv_ansatz`). -/
@[expose] noncomputable def rxGateCLM8 (j : Fin 8) (θ : ℝ) :
    QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8 :=
  (Complex.cos (θ / 2) : ℂ) • ContinuousLinearMap.id ℂ _ -
    (Complex.I * Complex.sin (θ / 2)) • pauliXCLM8 j

/-- Every $R_X(\theta)$ rotation on qubit $j \in \mathrm{Fin}\;8$ is equivariant with respect
to `qubitHorizFlipRep`, and hence fixed by `twirlingOp qubitHorizFlipRep` (Section 6.3). -/
theorem rxGate_isEquivariant_qubitHorizFlip (j : Fin 8) (θ : ℝ) :
    IsEquivariant
      (fun g ψ ↦ (qubitHorizFlipRep g :
        QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8) ψ)
      (fun g ψ ↦ (qubitHorizFlipRep g :
        QuantumInformation.QubitSpace 8 →L[ℂ] QuantumInformation.QubitSpace 8) ψ)
      (rxGateCLM8 j θ) := by
  have hcomm : ∀ ψ : QuantumInformation.QubitSpace 8,
      pauliXCLM8 j (qubitHorizFlipCLM ψ) = qubitHorizFlipCLM (pauliXCLM8 j ψ) := by
    intro ψ
    refine WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
    simp [horizFlipBits_bitFlip_comm]
  intro g ψ
  obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective g
  rcases zmod2_eq_zero_or_one v with rfl | rfl
  · dsimp only
    rw [ofAdd_zero, qubitHorizFlipRep_one]
    rfl
  · dsimp only
    rw [qubitHorizFlipRep_ofAdd_one]
    refine WithLp.ofLp_injective 2 (funext fun b ↦ ?_)
    simp [rxGateCLM8, hcomm ψ, sub_eq_add_neg]

/-- Fixed-point verification $\mathcal{T}_\phi(R_X(\theta)) = R_X(\theta)$ under the
$\mathbb{Z}_2$ horizontal-flip representation (Section 6.3). -/
theorem twirlingOp_rxGate_eq_self (j : Fin 8) (θ : ℝ) :
    twirlingOp qubitHorizFlipRep (rxGateCLM8 j θ) = rxGateCLM8 j θ :=
  (isEquivariant_iff_twirlingOp_eq qubitHorizFlipRep (rxGateCLM8 j θ)).mp
    (rxGate_isEquivariant_qubitHorizFlip j θ)

end QubitHorizontalFlipSymmetry

section ErrataCounterexamples

/-- Counterexample 1 (`README.md#formalization-notes` §1): on $\mathcal{H} = \mathbb{R}^2$ with
hyperplane
$W = \{x \in \mathbb{R}^2 : x_1 = 1\}$ ($a = e_1 \ne 0$, $b = 1$), projection centre
$p = (0, 0)$ ($\alpha = 0 < 1$), and unit sphere point $x = (\frac{\sqrt{3}}{2}, \frac{1}{2})
\in \mathbb{S}_{\mathbb{R}^2}$ ($x_1 = \frac{1}{2} > 0$), Definition 3.1's literal orthogonal
formula `orthoHyperplaneProj` leaves the $0$-th coordinate unchanged at $\frac{\sqrt{3}}{2}$,
whereas `mapProj 0` (Lemma 3.4) yields $\sqrt{3}$. -/
theorem counterexample_defnPWp_not_central :
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := snocVec (WithLp.toLp 2 ![Real.sqrt 3 / 2]) (1 / 2)
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (orthoHyperplaneProj (𝕜 := ℝ) a 1 p x) 0 ≠
        (mapProj gnomonicParam gnomonicParam_lt_one x) 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [snocVec_mem_sphere_iff, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have hortho : (orthoHyperplaneProj (𝕜 := ℝ) (EuclideanSpace.single (1 : Fin 2) 1) 1 0
        (snocVec (WithLp.toLp 2 ![Real.sqrt 3 / 2]) (1 / 2))) 0 = Real.sqrt 3 / 2 := by
      simp [orthoHyperplaneProj_def, orthoHyperplaneProjZero_def, EuclideanSpace.single,
        snocVec_def]
    have hmap0 : @mapProj 1 gnomonicParam gnomonicParam_lt_one =
        @mapProj 1 ((0 : ℝ) : WithBot ℝ) (by norm_num) := rfl
    have hmap : (mapProj gnomonicParam gnomonicParam_lt_one
        (snocVec (WithLp.toLp 2 ![Real.sqrt 3 / 2]) (1 / 2))) 0 = Real.sqrt 3 := by
      rw [hmap0, mapProj_coe]
      simp only [PiLp.smul_apply, smul_eq_mul, initCoords_snocVec, lastCoord_snocVec,
        Matrix.cons_val_zero]
      ring
    rw [hortho, hmap]
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Counterexample 1b (`README.md#formalization-notes` §1): for every finite
$\alpha = (r : \mathbb{R}) < 1$, `mapProj (r : WithBot ℝ)` fails scalar homogeneity at
$x = (1, 1) \in \mathbb{R}^2$ and hence is not in $\mathscr{B}(\mathbb{R}^2; \mathbb{R}^1)$. -/
theorem counterexample_mapProj_not_linear (r : ℝ)
    (hr : ((r : ℝ) : WithBot ℝ) < (1 : ℝ)) :
    let x : EuclideanSpace ℝ (Fin 2) := snocVec (WithLp.toLp 2 ![1]) 1
    mapProj (r : WithBot ℝ) hr ((2 : ℝ) • x) ≠
      (2 : ℝ) • mapProj (r : WithBot ℝ) hr x := by
  dsimp only
  have hr1 : r < 1 := WithBot.coe_lt_coe.mp hr
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  have h2r : 2 - r ≠ 0 := by linarith
  have hinit : initCoords ((2 : ℝ) • snocVec (WithLp.toLp 2 ![1]) 1) 0 = 2 := by
    rw [initCoords_def, PiLp.smul_apply, smul_eq_mul, ← initCoords_apply, initCoords_snocVec]
    simp
  have hlast : lastCoord ((2 : ℝ) • snocVec (WithLp.toLp 2 ![1]) 1) = 2 := by
    rw [lastCoord_def, PiLp.smul_apply, smul_eq_mul, ← lastCoord_def, lastCoord_snocVec]
    norm_num
  intro h_eq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h_eq
  rw [mapProj_coe, mapProj_coe] at h0
  simp only [PiLp.smul_apply, smul_eq_mul, hinit, hlast, initCoords_snocVec, lastCoord_snocVec,
    Matrix.cons_val_zero] at h0
  rw [div_self h1r, mul_one, mul_one] at h0
  have hdiv : (1 - r) / (2 - r) = 1 := by linarith
  rw [div_eq_one_iff_eq h2r] at hdiv
  linarith

/-- Counterexample 2a (`README.md#formalization-notes` §2): for $n = 1$,
$\alpha = -1 \in (-\infty, 1)$, and
$x = (3) \in \mathbb{R}^1$ ($s = \|x\| = 3$), the quadratic coefficient $B_{\mathrm{paper}} =
-2\alpha s = 6$ printed in Lemma 4.2 yields negative discriminant $B_{\mathrm{paper}}^2 -
4AC = -224 < 0$ (no real root), whereas the true value is $E_{-1}(x)_1 = -\frac{5}{13}$. -/
theorem counterexample_firstcoordinate_B_formula :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let r : ℝ := -1
    let s : ℝ := ‖x‖
    let A : ℝ := s ^ 2 + (1 - r) ^ 2
    let B_paper : ℝ := -2 * r * s
    let C : ℝ := s ^ 2 * r ^ 2 - (1 - r) ^ 2
    lastCoord (reverseMapProj stereographicParam stereographicParam_lt_one x) = -5 / 13 ∧
      B_paper ^ 2 - 4 * A * C = -224 ∧
      B_paper ^ 2 - 4 * A * C < 0 := by
  dsimp only
  have hs : ‖(WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1))‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hrev1 : @reverseMapProj 1 stereographicParam stereographicParam_lt_one =
      @reverseMapProj 1 ((-1 : ℝ) : WithBot ℝ) (by norm_num) := rfl
  have hlast : lastCoord (reverseMapProj stereographicParam stereographicParam_lt_one
      (WithLp.toLp 2 ![3])) = -5 / 13 := by
    rw [hrev1]
    have h := reverseMapProj_lastCoord_real (-1) (by norm_num) (WithLp.toLp 2 ![3])
    have hxR : (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) ∈
        projRange 1 ((-1 : ℝ) : WithBot ℝ) :=
      mem_projRange_of_neg_one_le (le_refl (-1))
    dsimp only at h
    split_ifs at h with hmem
    · rw [hs] at h
      have hdisc : (-2 * (-1 : ℝ) * 3 ^ 2) ^ 2 -
          4 * (3 ^ 2 + (1 - (-1 : ℝ)) ^ 2) * (3 ^ 2 * (-1 : ℝ) ^ 2 - (1 - (-1 : ℝ)) ^ 2) =
            8 ^ 2 := by
        norm_num
      rw [hdisc, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at h
      norm_num at h
      linarith
    · exact absurd hxR hmem
  have hdisc_val : (-2 * (-1 : ℝ) *
      ‖(WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1))‖) ^ 2 -
      4 * (‖(WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + (1 - -1) ^ 2) *
        (‖(WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 * (-1) ^ 2 - (1 - -1) ^ 2) =
      -224 := by
    rw [hs]
    norm_num
  refine ⟨hlast, hdisc_val, ?_⟩
  linarith

/-- Counterexample 2b (`README.md#formalization-notes` §2): positive-discriminant witness for
$n = 1$, $\alpha = -1$, and $x = (1/2) \in \mathbb{R}^1$ ($s = \|x\| = 1/2$). Here the printed
discriminant $B_{\mathrm{paper}}^2 - 4AC = 259/4 > 0$ is strictly positive, yet the printed root
$\frac{-B_{\mathrm{paper}} + \sqrt{B_{\mathrm{paper}}^2 - 4AC}}{2A} = \frac{-2 + \sqrt{259}}{17}$
disagrees with the true value $E_{-1}(x)_1 = \frac{15}{17}$. -/
theorem counterexample_firstcoordinate_B_formula_pos_disc :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let r : ℝ := -1
    let s : ℝ := ‖x‖
    let A : ℝ := s ^ 2 + (1 - r) ^ 2
    let B_paper : ℝ := -2 * r * s
    let C : ℝ := s ^ 2 * r ^ 2 - (1 - r) ^ 2
    0 < B_paper ^ 2 - 4 * A * C ∧
      lastCoord (reverseMapProj stereographicParam stereographicParam_lt_one x) = 15 / 17 ∧
      lastCoord (reverseMapProj stereographicParam stereographicParam_lt_one x) ≠
        (-B_paper + Real.sqrt (B_paper ^ 2 - 4 * A * C)) / (2 * A) := by
  dsimp only
  have hs : ‖(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1))‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp
  have hrev1 : @reverseMapProj 1 stereographicParam stereographicParam_lt_one =
      @reverseMapProj 1 ((-1 : ℝ) : WithBot ℝ) (by norm_num) := rfl
  have hdisc_pos : 0 < (-2 * (-1 : ℝ) *
      ‖(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1))‖) ^ 2 -
      4 * (‖(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + (1 - -1) ^ 2) *
        (‖(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 * (-1) ^ 2 - (1 - -1) ^ 2) := by
    rw [hs]
    norm_num
  have hlast : lastCoord (reverseMapProj stereographicParam stereographicParam_lt_one
      (WithLp.toLp 2 ![1 / 2])) = 15 / 17 := by
    rw [hrev1]
    have h := reverseMapProj_lastCoord_real (-1) (by norm_num) (WithLp.toLp 2 ![1 / 2])
    have hxR : (WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) ∈
        projRange 1 ((-1 : ℝ) : WithBot ℝ) :=
      mem_projRange_of_neg_one_le (le_refl (-1))
    dsimp only at h
    split_ifs at h with hmem
    · rw [hs] at h
      have hdisc : (-2 * (-1 : ℝ) * (1 / 2) ^ 2) ^ 2 -
          4 * ((1 / 2) ^ 2 + (1 - (-1 : ℝ)) ^ 2) *
            ((1 / 2) ^ 2 * (-1 : ℝ) ^ 2 - (1 - (-1 : ℝ)) ^ 2) = 8 ^ 2 := by
        norm_num
      rw [hdisc, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] at h
      norm_num at h
      linarith
    · exact absurd hxR hmem
  refine ⟨hdisc_pos, hlast, ?_⟩
  rw [hlast, hs]
  intro h_eq
  have hnum : (-(-2 * -1 * (1 / 2)) + Real.sqrt ((-2 * -1 * (1 / 2)) ^ 2 -
      4 * ((1 / 2) ^ 2 + (1 - -1) ^ 2) * ((1 / 2) ^ 2 * (-1) ^ 2 - (1 - -1) ^ 2))) /
      (2 * ((1 / 2) ^ 2 + (1 - -1) ^ 2)) =
      (-1 + Real.sqrt (259 / 4)) / (17 / 2) := by
    ring_nf
  rw [hnum] at h_eq
  have hsqrt : Real.sqrt (259 / 4) = 17 / 2 := by linarith
  have hsq : Real.sqrt (259 / 4) ^ 2 = (17 / 2) ^ 2 := congrArg (· ^ 2) hsqrt
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample 3 (`README.md#formalization-notes` §3): for $n = 1$, $\alpha = -\infty$, and
$x = (2) \in \mathbb{R}^1 \setminus R_{-\infty}$ ($\|x\| = 2 > 1$), we have
$E_{-\infty}(x)_1 = 0 \ne 1$ (contradicting the printed formula $E_{-\infty}(x)_n = 1$ for
$x \notin R_{-\infty}$ in Lemma 4.2). -/
theorem counterexample_firstcoordinate_negInfty_outside :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    x ∉ projRange 1 orthographicParam ∧
      lastCoord (reverseOrthographic x) = 0 ∧
      lastCoord (reverseOrthographic x) ≠ 1 := by
  dsimp only
  have hs : ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hxR : (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) ∉
      projRange 1 orthographicParam := by
    rw [orthographicParam, mem_projRange_negInfty, mem_closedBall_zero_iff, hs]
    norm_num
  have hlast : lastCoord (reverseOrthographic (WithLp.toLp 2 ![2])) = 0 := by
    dsimp only [reverseOrthographic, orthographicParam]
    rw [reverseMapProj_lastCoord_negInfty orthographicParam_lt_one, hs]
    norm_num
  refine ⟨hxR, hlast, ?_⟩
  rw [hlast]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2407_19906
