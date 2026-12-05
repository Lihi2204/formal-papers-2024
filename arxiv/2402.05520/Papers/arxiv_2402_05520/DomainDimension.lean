module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Katrine von Bornemann
   Hjelmborg, Frederic Latremoliere, "Domains of quantum metrics on AF algebras",
   arXiv:2402.05520, https://arxiv.org/abs/2402.05520. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Papers.arxiv_2402_05520.Defs

/-!
# Theorem 1.4 and Section 2: Domain and Dimension of Compact Quantum Metric Spaces

This module formalizes Theorem 1.4 (`\label{t:af-lip}`, `main3.tex:238-258`) and Section 2
(`main3.tex:261-339`) of *Domains of quantum metrics on AF algebras* (`arXiv:2402.05520`) by
Konrad Aguilar, Katrine von Bornemann Hjelmborg, and Frédéric Latrémolière, using standard Lean
axioms:

* **Theorem 1.4**: For a unital AF-algebra $A = \overline{\bigcup_n A_n}$
  with faithful tracial state $\tau$, $\tau$-preserving conditional expectations $E_n : A \to A_n$,
  and positive null sequence $\beta$, the seminorm $L_\beta(a) = \sup_n \|a - E_n(a)\| / \beta(n)$
  defines compact quantum metric space structures $(A, L_\beta)$ and $(A_n, L_\beta|_{A_n})$ with
  quantum Gromov–Hausdorff propinquity $\Lambda((A_n, L_\beta|_{A_n}), (A, L_\beta)) \le \beta(n)$
  converging to $0$.
* **Theorem 2.1**: A real Banach space $A$ admitting a seminorm $L$ on a
  dense subspace $\mathrm{dom}(L)$ with finite-dimensional kernel $K$ and compact unit-ball image
  in $A / K$ is finite-dimensional if and only if $\mathrm{dom}(L) = A$.
* **Corollary 2.2**: For a compact quantum metric space $(A, L)$, the unital
  $C^*$-algebra $A$ is finite-dimensional over $\mathbb{C}$ if and only if
  $\mathrm{dom}(L) = \mathfrak{sa}(A)$.
* **Lemma 2.3**: For every $a \in A$, $\|a - E_n(a)\|_A \to 0$.
* **Theorem 2.4**: For $a \in A \setminus \bigcup_n A_n$, the sequences
  $\beta_a(n) = \|a - E_n(a)\|_A$ and $\beta_a^\infty(n) = \|a - E_n(a)\|_A^2$ are positive null
  sequences with $L_{\beta_a}(a) = 1$ and $L_{\beta_a^\infty}(a) = \infty$, so $L_{\beta_a}$ and
  $L_{\beta_a^\infty}$ have distinct domains and are not equivalent.
-/

public section

open scoped ENNReal NNReal ComplexOrder ComplexStarModule Topology Pointwise
open scoped PaperLib.CStarAlgebra.Inclusion

namespace Papers.arxiv_2402_05520

/-! ### Theorem 1.4: AF compact quantum metric spaces -/

section Theorem1_4

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If $a \in A_N$ in a monotone filtration, then $E_n(a) = a$ for all $n \ge N$, so
$L_\beta(a) < \infty$ whenever $\beta(n) > 0$ for all $n$. -/
theorem afLipSeminorm_lt_top_of_mem_stage (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) {N : ℕ} {a : A} (ha : a ∈ seq N) :
    afLipSeminorm seq E β a < ⊤ := by
  have hle : afLipSeminorm seq E β a ≤
      (Finset.range N).sup
        (fun n : ℕ ↦ (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β n)) := by
    rw [afLipSeminorm_apply]
    refine iSup_le fun n ↦ ?_
    by_cases hn : n < N
    · exact Finset.le_sup (f := fun m : ℕ ↦ (‖a - (E m a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β m))
        (Finset.mem_range.mpr hn)
    · have hmem : a ∈ seq n := hmono (Nat.le_of_not_lt hn) ha
      have hfix : (E n a : A) = a := by
        simpa using congrArg Subtype.val ((E n).map_inclusion ⟨a, hmem⟩)
      simp [hfix]
  refine hle.trans_lt ((Finset.sup_lt_iff (by simp)).mpr fun n _ ↦ ?_)
  exact ENNReal.div_lt_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr (hβ n)).ne'

/-- The complex Lipschitz domain of `afLipSeminorm seq E β` is norm-dense in $A$. -/
theorem dense_lipschitzSubmodule_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) :
    Dense ((afLipSeminorm seq E β).lipschitzSubmodule : Set A) := by
  refine hdense.mono ?_
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨N, hN⟩
  rw [SetLike.mem_coe, CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
  exact afLipSeminorm_lt_top_of_mem_stage seq hmono E hβ hN

/-- The self-adjoint domain of `afLipSeminorm seq E β` is norm-dense in $\mathfrak{sa}(A)$. -/
theorem dense_selfAdjointDomain_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) :
    Dense (selfAdjointDomain (afLipSeminorm seq E β) : Set (selfAdjoint A)) :=
  (dense_selfAdjointDomain_iff _).mpr
    (dense_lipschitzSubmodule_afLipSeminorm seq hmono hdense E hβ)

/-- When $A_0 = \mathbb{C} 1_A$, the kernel of `afLipSeminorm seq E β` is precisely
$\mathbb{C} 1_A$. -/
theorem afLipSeminorm_eq_zero_iff (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (h0 : seq 0 = ⊥)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (β : ℕ → ℝ) (a : A) :
    afLipSeminorm seq E β a = 0 ↔ ∃ c : ℂ, a = c • (1 : A) := by
  constructor
  · intro ha
    have h0le : (‖a - (E 0 a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β 0) ≤ 0 := by
      simpa [ha] using div_le_afLipSeminorm seq E β a 0
    have hdiv0 : (‖a - (E 0 a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (β 0) = 0 :=
      le_antisymm h0le bot_le
    have hnum0 : (‖a - (E 0 a : A)‖₊ : ℝ≥0∞) = 0 := by
      rcases ENNReal.div_eq_zero_iff.mp hdiv0 with h | h
      · exact h
      · exact absurd h ENNReal.ofReal_ne_top
    have haeq : a = (E 0 a : A) := sub_eq_zero.mp (nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp hnum0))
    have hmem : a ∈ (⊥ : Subalgebra ℂ A) := by
      rw [haeq]
      change (E 0 a : A) ∈ (⊥ : StarSubalgebra ℂ A)
      exact h0 ▸ (E 0 a).2
    rcases Algebra.mem_bot.mp hmem with ⟨c, hc⟩
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩
    rw [afLipSeminorm_apply]
    refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
    simp

/-- For the base state $\omega$ induced by a tracial state $\tau$, the centered self-adjoint unit
ball of `afLipSeminorm seq E β` is totally bounded in $A$. -/
theorem totallyBounded_centeredSelfAdjointUnitBall_afLipSeminorm
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    TotallyBounded ((afLipSeminorm seq E β).centeredSelfAdjointUnitBall
      (weakDualOfPositiveLinearMap τ)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hβ_lim) (ε / 2) (half_pos hε)
  have hβN : β N < ε / 2 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos N)] at hdist
    exact hdist
  have : ProperSpace (seq N) := FiniteDimensional.proper ℂ (seq N)
  have hK_comp : IsCompact (Metric.closedBall (0 : seq N) (β 0)) :=
    isCompact_closedBall (0 : seq N) (β 0)
  have hImg_tb : TotallyBounded (((↑) : seq N → A) '' Metric.closedBall (0 : seq N) (β 0)) :=
    (hK_comp.image continuous_subtype_val).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hImg_tb (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun b hb ↦ ?_⟩
  rw [CStarAlgebra.ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff] at hb
  rcases hb with ⟨a, ha_ball, rfl⟩
  have ha_le : afLipSeminorm seq E β a ≤ 1 := ha_ball.2
  have hE0 : (E 0 a : A) = weakDualOfPositiveLinearMap τ a • (1 : A) := by
    simpa [weakDualOfPositiveLinearMap_apply] using
      expectation_bot_eq_smul_one h0 hτ_tr.map_one (E 0) (hE 0) a
  have hb_norm : ‖a - weakDualOfPositiveLinearMap τ a • (1 : A)‖ ≤ β 0 := by
    rw [← hE0]
    exact norm_sub_expectation_le_of_afLipSeminorm_le_one seq E hβ_pos ha_le 0
  set b' : A := a - weakDualOfPositiveLinearMap τ a • (1 : A)
  have hEN_b' : (E N b' : A) = (E N a : A) - weakDualOfPositiveLinearMap τ a • (1 : A) := by
    change (E N (a - weakDualOfPositiveLinearMap τ a • (1 : A)) : A) = _
    rw [map_sub, map_smul, map_one]
    rfl
  have hb'_diff : b' - (E N b' : A) = a - (E N a : A) := by
    rw [hEN_b']
    change (a - weakDualOfPositiveLinearMap τ a • (1 : A)) -
      ((E N a : A) - weakDualOfPositiveLinearMap τ a • (1 : A)) = a - (E N a : A)
    abel
  have happrox : ‖b' - (E N b' : A)‖ ≤ β N := by
    rw [hb'_diff]
    exact norm_sub_expectation_le_of_afLipSeminorm_le_one seq E hβ_pos ha_le N
  have hEN_mem : E N b' ∈ Metric.closedBall (0 : seq N) (β 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((E N).norm_map_le b').trans hb_norm
  have hcov_EN : (E N b' : A) ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) :=
    ht_cov ⟨E N b', hEN_mem, rfl⟩
  rcases Set.mem_iUnion₂.mp hcov_EN with ⟨y, hy_t, hy_ball⟩
  refine Set.mem_iUnion₂.mpr ⟨y, hy_t, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  calc dist b' y ≤ dist b' (E N b' : A) + dist (E N b' : A) y := dist_triangle _ _ _
    _ = ‖b' - (E N b' : A)‖ + dist (E N b' : A) y := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add (happrox.trans_lt hβN) hy_ball
    _ = ε := add_halves ε

/-- `afLipSeminorm seq E β` satisfies Rieffel's compact quantum metric space property. -/
theorem isCompactQuantumMetric_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    (afLipSeminorm seq E β).IsCompactQuantumMetric :=
  ((afLipSeminorm seq E β).isCompactQuantumMetric_of_totallyBounded
    (dense_lipschitzSubmodule_afLipSeminorm seq hmono hdense E hβ_pos)
    (totallyBounded_centeredSelfAdjointUnitBall_afLipSeminorm seq h0 hτ_tr E hE hβ_pos hβ_lim)).1

/-- `afLipSeminorm seq E β` is an $L$-seminorm on $A$. -/
theorem isLSeminorm_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm (afLipSeminorm seq E β) :=
  PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_iff.mpr
    ⟨dense_lipschitzSubmodule_afLipSeminorm seq hmono hdense E hβ_pos,
      afLipSeminorm_eq_zero_iff seq h0 E β,
      isCompactQuantumMetric_afLipSeminorm seq h0 hmono hdense hτ_tr E hE hβ_pos hβ_lim⟩

/-- `afLipSeminorm seq E β` is a closed $L$-seminorm on $A$ (Theorem 1.4, part 1). -/
theorem isClosedLSeminorm_afLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    IsClosedLSeminorm (afLipSeminorm seq E β) :=
  isClosedLSeminorm_of_isLSeminorm
    (isLSeminorm_afLipSeminorm seq h0 hmono hdense hτ_tr E hE hβ_pos hβ_lim)
    (isClosed_selfAdjointUnitBall_afLipSeminorm seq E hβ_pos)

/-- For each stage $n \in \mathbb{N}$, the restriction `afStageLipSeminorm seq E β n` is an
$L$-seminorm on the finite-dimensional subalgebra $A_n$. -/
theorem isLSeminorm_afStageLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) (hmono : Monotone seq)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (n : ℕ) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm (afStageLipSeminorm seq E β n) := by
  refine PaperLib.CStarAlgebra.ExtendedLipSeminorm.isLSeminorm_of_finiteDimensional
    (afStageLipSeminorm seq E β n) ?_ ?_
  · have htop : ((afStageLipSeminorm seq E β n).lipschitzSubmodule : Set (seq n)) = Set.univ := by
      ext a
      simp only [SetLike.mem_coe, CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff,
        afStageLipSeminorm_apply, Set.mem_univ, iff_true]
      exact afLipSeminorm_lt_top_of_mem_stage seq hmono E hβ_pos a.2
    rw [htop]
    exact dense_univ
  · intro a
    rw [afStageLipSeminorm_apply, afLipSeminorm_eq_zero_iff seq h0 E β (a : A)]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩

/-- For each stage $n \in \mathbb{N}$, the restriction `afStageLipSeminorm seq E β n` is a closed
$L$-seminorm on $A_n$ (Theorem 1.4, part 2). -/
theorem isClosedLSeminorm_afStageLipSeminorm (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    [∀ k, FiniteDimensional ℂ (seq k)]
    (h0 : seq 0 = ⊥) (hmono : Monotone seq)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (n : ℕ) :
    IsClosedLSeminorm (afStageLipSeminorm seq E β n) := by
  refine isClosedLSeminorm_of_isLSeminorm
    (isLSeminorm_afStageLipSeminorm seq h0 hmono E hβ_pos n) ?_
  have hpre : (afStageLipSeminorm seq E β n).selfAdjointUnitBall =
      ((↑) : seq n → A) ⁻¹' (afLipSeminorm seq E β).selfAdjointUnitBall := by
    ext a
    simp only [CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff, Set.mem_preimage,
      afStageLipSeminorm_apply]
    constructor
    · rintro ⟨hsa, hle⟩
      exact ⟨by change star ((seq n).subtype a) = (seq n).subtype a
                rw [← map_star]; exact congrArg (seq n).subtype hsa, hle⟩
    · rintro ⟨hsa, hle⟩
      exact ⟨Subtype.ext hsa, hle⟩
  rw [hpre]
  exact (isClosed_selfAdjointUnitBall_afLipSeminorm seq E hβ_pos).preimage continuous_subtype_val

end Theorem1_4

/-! ### Latrémolière's Bridge, Trek, and Quantum Gromov–Hausdorff Propinquity -/

section QuantumPropinquity

universe u v

/-- A **quantum bridge** (Latrémolière 2013) from a unital $C^*$-algebra $A$ to a unital
$C^*$-algebra $B$ consists of an ambient unital $C^*$-algebra $D$, injective unital
$*$-homomorphisms $\pi_A : A \to D$ and $\pi_B : B \to D$, and a pivot $x \in D$ with
$\|x\| \le 1$ whose $1$-level state set $S_1(D \mid x)$ is nonempty. -/
structure QuantumBridge (A : Type u) (B : Type v)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] where
  /-- Ambient unital $C^*$-algebra $D$. -/
  D : Type (max u v)
  /-- $C^*$-algebra structure on $D$. -/
  [cstarD : CStarAlgebra D]
  /-- Partial order on $D$. -/
  [orderD : PartialOrder D]
  /-- Star-ordered ring structure on $D$. -/
  [starOrderD : StarOrderedRing D]
  /-- Unital $*$-homomorphism $\pi_A : A \to D$. -/
  πA : A →⋆ₐ[ℂ] D
  /-- Unital $*$-homomorphism $\pi_B : B \to D$. -/
  πB : B →⋆ₐ[ℂ] D
  /-- Injectivity of $\pi_A$. -/
  injective_πA : Function.Injective πA
  /-- Injectivity of $\pi_B$. -/
  injective_πB : Function.Injective πB
  /-- The bridge pivot $x \in D$. -/
  pivot : D
  /-- Contraction bound $\|x\| \le 1$. -/
  norm_pivot_le_one : ‖pivot‖ ≤ 1
  /-- Nonemptiness of the $1$-level state space $S_1(D \mid x)$. -/
  pivotState_nonempty :
    {ω ∈ TauCeti.stateSpace D | ∀ d : D, ω (pivot * d) = ω d ∧ ω (d * pivot) = ω d}.Nonempty

attribute [local instance] QuantumBridge.cstarD QuantumBridge.orderD QuantumBridge.starOrderD

/-- The $1$-level state set $S_1(D \mid x)$ associated to a quantum bridge $\gamma$. -/
def QuantumBridge.pivotStateSpace {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B) : Set (WeakDual ℂ γ.D) :=
  {ω ∈ TauCeti.stateSpace γ.D | ∀ d : γ.D, ω (γ.pivot * d) = ω d ∧ ω (d * γ.pivot) = ω d}

/-- Definitional unfolding of `QuantumBridge.pivotStateSpace`. -/
theorem QuantumBridge.pivotStateSpace_def {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B) :
    γ.pivotStateSpace =
      {ω ∈ TauCeti.stateSpace γ.D | ∀ d : γ.D, ω (γ.pivot * d) = ω d ∧ ω (d * γ.pivot) = ω d} := by
  rfl

/-- Membership characterization for `QuantumBridge.pivotStateSpace`. -/
@[simp, grind =]
theorem QuantumBridge.mem_pivotStateSpace_iff {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {γ : QuantumBridge A B} {ω : WeakDual ℂ γ.D} :
    ω ∈ γ.pivotStateSpace ↔
      ω ∈ TauCeti.stateSpace γ.D ∧
        ∀ d : γ.D, ω (γ.pivot * d) = ω d ∧ ω (d * γ.pivot) = ω d := by
  rfl

/-- The **bridge reach** $\varrho(\gamma \mid L_A, L_B)$ of a quantum bridge $\gamma$ with respect
to extended Lip-seminorms $L_A$ on $A$ and $L_B$ on $B$. -/
noncomputable def bridgeReach {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) : ℝ≥0∞ :=
  max
    (⨆ a : LA.selfAdjointUnitBall,
      ⨅ b : LB.selfAdjointUnitBall, (‖γ.πA a.1 * γ.pivot - γ.pivot * γ.πB b.1‖₊ : ℝ≥0∞))
    (⨆ b : LB.selfAdjointUnitBall,
      ⨅ a : LA.selfAdjointUnitBall, (‖γ.πA a.1 * γ.pivot - γ.pivot * γ.πB b.1‖₊ : ℝ≥0∞))

/-- Definitional unfolding of `bridgeReach`. -/
theorem bridgeReach_def {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) :
    bridgeReach γ LA LB =
      max
        (⨆ a : LA.selfAdjointUnitBall,
          ⨅ b : LB.selfAdjointUnitBall, (‖γ.πA a.1 * γ.pivot - γ.pivot * γ.πB b.1‖₊ : ℝ≥0∞))
        (⨆ b : LB.selfAdjointUnitBall,
          ⨅ a : LA.selfAdjointUnitBall, (‖γ.πA a.1 * γ.pivot - γ.pivot * γ.πB b.1‖₊ : ℝ≥0∞)) := by
  rfl

/-- The **bridge height** $\varsigma(\gamma \mid L_A, L_B)$ of a quantum bridge $\gamma$ with
respect to extended Lip-seminorms $L_A$ on $A$ and $L_B$ on $B$. -/
noncomputable def bridgeHeight {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) : ℝ≥0∞ :=
  max
    (⨆ φ : TauCeti.stateSpace A,
      ⨅ ω : γ.pivotStateSpace,
        LA.mongeKantorovichEDist φ.1 (TauCeti.pullbackFunctional A γ.πA ω.1))
    (⨆ ψ : TauCeti.stateSpace B,
      ⨅ ω : γ.pivotStateSpace,
        LB.mongeKantorovichEDist ψ.1 (TauCeti.pullbackFunctional B γ.πB ω.1))

/-- Definitional unfolding of `bridgeHeight`. -/
theorem bridgeHeight_def {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) :
    bridgeHeight γ LA LB =
      max
        (⨆ φ : TauCeti.stateSpace A,
          ⨅ ω : γ.pivotStateSpace,
            LA.mongeKantorovichEDist φ.1 (TauCeti.pullbackFunctional A γ.πA ω.1))
        (⨆ ψ : TauCeti.stateSpace B,
          ⨅ ω : γ.pivotStateSpace,
            LB.mongeKantorovichEDist ψ.1 (TauCeti.pullbackFunctional B γ.πB ω.1)) := by
  rfl

/-- The **bridge length** $\lambda(\gamma \mid L_A, L_B) = \max(\varsigma, \varrho)$. -/
noncomputable def bridgeLength {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) : ℝ≥0∞ :=
  max (bridgeHeight γ LA LB) (bridgeReach γ LA LB)

/-- Definitional unfolding of `bridgeLength`. -/
theorem bridgeLength_def {A : Type u} {B : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) :
    bridgeLength γ LA LB = max (bridgeHeight γ LA LB) (bridgeReach γ LA LB) := by
  rfl

/-- A **quantum trek** (Latrémolière 2013) between compact quantum metric spaces $(A, L_A)$ and
$(B, L_B)$ is a finite nonempty chain of quantum bridges through intermediate compact quantum
metric spaces. -/
inductive QuantumTrek :
    ∀ {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      CStarAlgebra.ExtendedLipSeminorm A → CStarAlgebra.ExtendedLipSeminorm B → Type (u + 1)
  | single {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      {LA : CStarAlgebra.ExtendedLipSeminorm A} {LB : CStarAlgebra.ExtendedLipSeminorm B}
      (γ : QuantumBridge A B) : QuantumTrek LA LB
  | cons {A C B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      {LA : CStarAlgebra.ExtendedLipSeminorm A} {LC : CStarAlgebra.ExtendedLipSeminorm C}
      {LB : CStarAlgebra.ExtendedLipSeminorm B}
      (hLC : IsClosedLSeminorm LC)
      (γ : QuantumBridge A C) (t : QuantumTrek LC LB) : QuantumTrek LA LB

/-- The **length** of a quantum trek is the sum of the lengths of its constituent bridges. -/
noncomputable def QuantumTrek.length :
    ∀ {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      {LA : CStarAlgebra.ExtendedLipSeminorm A} {LB : CStarAlgebra.ExtendedLipSeminorm B},
      QuantumTrek LA LB → ℝ≥0∞
  | _, _, _, _, _, _, _, _, LA, LB, QuantumTrek.single γ => bridgeLength γ LA LB
  | _, _, _, _, _, _, _, _, LA, _, @QuantumTrek.cons _ _ _ _ _ _ _ _ _ _ _ _ _ LC _ _ γ t =>
      bridgeLength γ LA LC + t.length

/-- The length of a single-bridge trek equals its bridge length. -/
@[simp, grind =]
theorem QuantumTrek.length_single {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {LA : CStarAlgebra.ExtendedLipSeminorm A} {LB : CStarAlgebra.ExtendedLipSeminorm B}
    (γ : QuantumBridge A B) :
    (QuantumTrek.single (LA := LA) (LB := LB) γ).length = bridgeLength γ LA LB := by
  rfl

/-- The **quantum Gromov–Hausdorff propinquity** $\Lambda((A, L_A), (B, L_B))$ of
Latrémolière (2013), defined as the infimum of lengths over all quantum treks from $(A, L_A)$
to $(B, L_B)$. -/
noncomputable def quantumPropinquity {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) : ℝ≥0∞ :=
  ⨅ t : QuantumTrek LA LB, t.length

/-- Definitional unfolding of `quantumPropinquity`. -/
theorem quantumPropinquity_def {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) :
    quantumPropinquity LA LB = ⨅ t : QuantumTrek LA LB, t.length := by
  rfl

/-- The quantum Gromov–Hausdorff propinquity is bounded above by the length of any single bridge. -/
theorem quantumPropinquity_le_bridgeLength {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (γ : QuantumBridge A B)
    (LA : CStarAlgebra.ExtendedLipSeminorm A)
    (LB : CStarAlgebra.ExtendedLipSeminorm B) :
    quantumPropinquity LA LB ≤ bridgeLength γ LA LB := by
  rw [quantumPropinquity_def]
  exact (iInf_le (fun t : QuantumTrek LA LB ↦ t.length) (QuantumTrek.single γ)).trans_eq
    (QuantumTrek.length_single γ)

/-- The canonical inclusion bridge from $A_n$ into $A$ with ambient algebra $D = A$, inclusion
$\pi_A = \iota_n$, identity $\pi_B = \mathrm{id}_A$, and pivot $1_A$. -/
abbrev afStageBridge {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (n : ℕ) (hS : (TauCeti.stateSpace A).Nonempty) :
    QuantumBridge (seq n) A where
  D := A
  πA := (seq n).subtype
  πB := StarAlgHom.id ℂ A
  injective_πA := Subtype.val_injective
  injective_πB := Function.injective_id
  pivot := 1
  norm_pivot_le_one := by
    by_cases hA : Nontrivial A
    · rw [norm_one]
    · rw [not_nontrivial_iff_subsingleton] at hA
      simp [Subsingleton.elim (1 : A) 0]
  pivotState_nonempty := by
    rcases hS with ⟨ω, hω⟩
    exact ⟨ω, hω, fun d ↦ by simp⟩

/-- The canonical inclusion bridge `afStageBridge seq n hS` has bridge height `0` because every
state $\varphi \in S(A_n)$ extends to $\varphi \circ E_n \in S(A)$. -/
theorem bridgeHeight_afStageBridge_eq_zero {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (β : ℕ → ℝ) (n : ℕ) (hS : (TauCeti.stateSpace A).Nonempty) :
    bridgeHeight (afStageBridge seq n hS)
      (afStageLipSeminorm seq E β n) (afLipSeminorm seq E β) = 0 := by
  rw [bridgeHeight_def]
  refine le_antisymm (max_le ?_ ?_) bot_le
  · refine iSup_le fun φ ↦ ?_
    let ω : WeakDual ℂ A :=
      StrongDual.toWeakDual ((WeakDual.toStrongDual φ.1).comp (E n).toContinuousLinearMap)
    have hω_apply : ∀ a : A, ω a = φ.1 (E n a) := fun a ↦ by
      change φ.1 ((E n).toContinuousLinearMap a) = φ.1 (E n a)
      rw [TauCeti.CStarConditionalExpectation.toContinuousLinearMap_apply]
    have hω_state : ω ∈ TauCeti.stateSpace A := by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun a ha ↦ ?_, ?_⟩
      · rw [hω_apply]
        exact TauCeti.map_nonneg_of_mem_stateSpace φ.2 (map_nonneg (E n) ha)
      · rw [hω_apply, map_one]
        exact TauCeti.map_one_of_mem_stateSpace φ.2
    have hω_piv : ω ∈ (afStageBridge seq n hS).pivotStateSpace :=
      ⟨hω_state, fun d ↦ by simp⟩
    have hpull : TauCeti.pullbackFunctional (seq n) (afStageBridge seq n hS).πA ω = φ.1 := by
      refine DFunLike.ext _ _ fun b ↦ ?_
      rw [TauCeti.pullbackFunctional_apply]
      exact (hω_apply (b : A)).trans (congrArg φ.1 ((E n).map_inclusion b))
    refine (iInf_le _ ⟨ω, hω_piv⟩).trans_eq ?_
    rw [hpull, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_self]
  · refine iSup_le fun ψ ↦ ?_
    have hψ_piv : ψ.1 ∈ (afStageBridge seq n hS).pivotStateSpace :=
      ⟨ψ.2, fun d ↦ by simp⟩
    have hpull : TauCeti.pullbackFunctional A (afStageBridge seq n hS).πB ψ.1 = ψ.1 := by
      refine DFunLike.ext _ _ fun a ↦ ?_
      rw [TauCeti.pullbackFunctional_apply]
      rfl
    refine (iInf_le _ ⟨ψ.1, hψ_piv⟩).trans_eq ?_
    rw [hpull, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_self]

/-- The canonical inclusion bridge `afStageBridge seq n hS` has bridge reach at most `β n`. -/
theorem bridgeReach_afStageBridge_le {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) {τ : A →ₚ[ℂ] ℂ} (hτ_faith : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (n : ℕ) (hS : (TauCeti.stateSpace A).Nonempty) :
    bridgeReach (afStageBridge seq n hS)
      (afStageLipSeminorm seq E β n) (afLipSeminorm seq E β) ≤ ENNReal.ofReal (β n) := by
  rw [bridgeReach_def]
  refine max_le ?_ ?_
  · refine iSup_le fun a ↦ ?_
    have ha_mem : (a.1 : A) ∈ (afLipSeminorm seq E β).selfAdjointUnitBall := by
      rw [CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff]
      refine ⟨?_, ?_⟩
      · change star ((seq n).subtype a.1) = (seq n).subtype a.1
        rw [← map_star]
        exact congrArg (seq n).subtype a.2.1
      · simpa [afStageLipSeminorm_apply] using a.2.2
    refine (iInf_le _ ⟨(a.1 : A), ha_mem⟩).trans ?_
    simp
  · refine iSup_le fun b ↦ ?_
    have hEb_mem : E n b.1 ∈ (afStageLipSeminorm seq E β n).selfAdjointUnitBall := by
      rw [CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff]
      refine ⟨?_, ?_⟩
      · change star (E n b.1) = E n b.1
        rw [← map_star (E n), b.2.1]
      · rw [afStageLipSeminorm_apply]
        exact (afLipSeminorm_expectation_le seq hmono hτ_faith E hE β n b.1).trans b.2.2
    refine (iInf_le _ ⟨E n b.1, hEb_mem⟩).trans ?_
    change (‖(E n b.1 : A) * 1 - 1 * b.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (β n)
    rw [mul_one, one_mul, ← nnNorm_neg, neg_sub, ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal
      (norm_sub_expectation_le_of_afLipSeminorm_le_one seq E hβ_pos b.2.2 n)

/-- The canonical inclusion bridge `afStageBridge seq n hS` has bridge length at most `β n`. -/
theorem bridgeLength_afStageBridge_le {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) {τ : A →ₚ[ℂ] ℂ} (hτ_faith : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (n : ℕ) (hS : (TauCeti.stateSpace A).Nonempty) :
    bridgeLength (afStageBridge seq n hS)
      (afStageLipSeminorm seq E β n) (afLipSeminorm seq E β) ≤ ENNReal.ofReal (β n) := by
  rw [bridgeLength_def, bridgeHeight_afStageBridge_eq_zero]
  exact max_le bot_le (bridgeReach_afStageBridge_le seq hmono hτ_faith E hE hβ_pos n hS)

/-- **Theorem 1.4 propinquity bound (`\label{t:af-lip}`, `main3.tex:251`)**: For every
$n \in \mathbb{N}$, $\Lambda((A_n, L_\beta|_{A_n}), (A, L_\beta)) \le \beta(n)$. -/
theorem quantumPropinquity_afStage_le_beta {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (n : ℕ) :
    quantumPropinquity (afStageLipSeminorm seq E β n) (afLipSeminorm seq E β) ≤
      ENNReal.ofReal (β n) := by
  have hS : (TauCeti.stateSpace A).Nonempty :=
    ⟨weakDualOfPositiveLinearMap τ, IsTracialState_mem_stateSpace hτ_tr⟩
  exact (quantumPropinquity_le_bridgeLength (afStageBridge seq n hS) _ _).trans
    (bridgeLength_afStageBridge_le seq hmono hτ_faith E hE hβ_pos n hS)

/-- **Theorem 1.4 propinquity convergence (`\label{t:af-lip}`, `main3.tex:255`)**:
$\lim_{n \to \infty} \Lambda((A_n, L_\beta|_{A_n}), (A, L_\beta)) = 0$. -/
theorem tendsto_quantumPropinquity_afStage_zero {A : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) {τ : A →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_faith : τ.IsFaithful)
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (hE : ∀ k, (E k).IsTracePreserving τ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ quantumPropinquity (afStageLipSeminorm seq E β n) (afLipSeminorm seq E β))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hβ_lim) (fun _ ↦ bot_le) ?_
  intro n
  exact quantumPropinquity_afStage_le_beta seq hmono hτ_tr hτ_faith E hE hβ_pos n

end QuantumPropinquity

/-! ### Theorem 2.1: Domain and finite dimensionality -/

section Theorem2_1

/-- The kernel submodule $K = \{a \in \mathrm{dom}(L) : L(a) = 0\}$ inside $A$ associated to a
seminorm $L$ defined on a subspace `domL : Submodule ℝ A`. -/
def kerSubmodule {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (domL : Submodule ℝ A) (L : Seminorm ℝ domL) : Submodule ℝ A where
  carrier := {a : A | ∃ ha : a ∈ domL, L ⟨a, ha⟩ = 0}
  zero_mem' := ⟨domL.zero_mem, map_zero L⟩
  add_mem' {a b} := by
    rintro ⟨ha, hLa⟩ ⟨hb, hLb⟩
    refine ⟨domL.add_mem ha hb, le_antisymm ?_ (apply_nonneg L _)⟩
    have hadd : (⟨a + b, domL.add_mem ha hb⟩ : domL) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [hadd]
    exact (map_add_le_add L ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [hLa, hLb, add_zero])
  smul_mem' r {a} := by
    rintro ⟨ha, hLa⟩
    refine ⟨domL.smul_mem r ha, ?_⟩
    have hsmul : (⟨r • a, domL.smul_mem r ha⟩ : domL) = r • ⟨a, ha⟩ := rfl
    rw [hsmul, map_smul_eq_mul, hLa, mul_zero]

/-- Definitional unfolding of `kerSubmodule`. -/
theorem kerSubmodule_def {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (domL : Submodule ℝ A) (L : Seminorm ℝ domL) :
    (kerSubmodule domL L : Set A) = {a : A | ∃ ha : a ∈ domL, L ⟨a, ha⟩ = 0} := by
  rfl

/-- Membership characterization for `kerSubmodule`. -/
@[simp, grind =]
theorem mem_kerSubmodule_iff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {domL : Submodule ℝ A} {L : Seminorm ℝ domL} {a : A} :
    a ∈ kerSubmodule domL L ↔ ∃ ha : a ∈ domL, L ⟨a, ha⟩ = 0 := by
  rfl

/-- **Theorem 2.1 (`\label{fd-qcms-thm}`, `main3.tex:264-276`)**: Let $A$ be a real Banach space
and let $L$ be a seminorm on a dense subspace $\mathrm{dom}(L) \subseteq A$ such that
$K = \{a \in \mathrm{dom}(L) : L(a) = 0\}$ is finite-dimensional and the image of
$\{a \in \mathrm{dom}(L) : L(a) \le 1\}$ in $A / K$ is compact. Then $A$ is finite-dimensional
over $\mathbb{R}$ if and only if $\mathrm{dom}(L) = A$. -/
theorem finiteDimensional_iff_domain_eq_top
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (domL : Submodule ℝ A) (L : Seminorm ℝ domL)
    (hdense : Dense (domL : Set A))
    [FiniteDimensional ℝ (kerSubmodule domL L)]
    (hcomp : IsCompact (Submodule.Quotient.mk (p := kerSubmodule domL L) ''
      {a : A | ∃ ha : a ∈ domL, L ⟨a, ha⟩ ≤ 1})) :
    FiniteDimensional ℝ A ↔ domL = ⊤ := by
  constructor
  · intro hfin
    have hcl : IsClosed (domL : Set A) := Submodule.isClosed_of_finiteDimensional domL
    have htop : (domL : Set A) = Set.univ := by
      rw [← hcl.closure_eq, hdense.closure_eq]
    exact SetLike.coe_injective htop
  · intro hdom
    let K : Submodule ℝ A := kerSubmodule domL L
    have hK_cl : IsClosed (K : Set A) := Submodule.isClosed_of_finiteDimensional K
    let B₁ : Set (A ⧸ K) :=
      Submodule.Quotient.mk (p := K) '' {a : A | ∃ ha : a ∈ domL, L ⟨a, ha⟩ ≤ 1}
    let F : ℕ → Set (A ⧸ K) := fun n ↦ ((n + 1 : ℝ)) • B₁
    have hF_comp : ∀ n : ℕ, IsCompact (F n) := fun n ↦ hcomp.smul ((n + 1 : ℝ))
    have hF_cl : ∀ n : ℕ, IsClosed (F n) := fun n ↦ (hF_comp n).isClosed
    have hF_cov : ⋃ n : ℕ, F n = Set.univ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have ha : a ∈ domL := hdom.symm ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := exists_nat_gt (L ⟨a, ha⟩)
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      refine ⟨n, ?_⟩
      refine Set.mem_smul_set.mpr ⟨Submodule.Quotient.mk (((n + 1 : ℝ)⁻¹) • a), ?_, ?_⟩
      · refine ⟨((n + 1 : ℝ)⁻¹) • a, ⟨domL.smul_mem _ ha, ?_⟩, rfl⟩
        have hsmul : (⟨((n + 1 : ℝ)⁻¹) • a, domL.smul_mem _ ha⟩ : domL) =
            ((n + 1 : ℝ)⁻¹) • (⟨a, ha⟩ : domL) := rfl
        rw [hsmul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc (n + 1 : ℝ)⁻¹ * L ⟨a, ha⟩ ≤ (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ) := by
              gcongr
              linarith
          _ = 1 := inv_mul_cancel₀ hn_pos.ne'
      · rw [← Submodule.Quotient.mk_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_cl hF_cov
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hball_sub : Metric.closedBall x₀ (r / 2) ⊆ F n := by
      intro y hy
      exact interior_subset (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hy))
    have hball_comp : IsCompact (Metric.closedBall x₀ (r / 2)) :=
      (hF_comp n).of_isClosed_subset Metric.isClosed_closedBall hball_sub
    have hfinQ : FiniteDimensional ℝ (A ⧸ K) :=
      FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr_pos) hball_comp
    exact Module.Finite.of_submodule_quotient K

end Theorem2_1

/-! ### Corollary 2.2: Domain of a closed L-seminorm and dimension -/

section Corollary2_2

/-- The $\mathbb{R}$-linear equivalence
$\mathfrak{sa}(A) \times \mathfrak{sa}(A) \simeq_{\mathbb{R}} A$ mapping
$(u, v) \mapsto u + i v$ with inverse $x \mapsto (\Re x, \Im x)$. -/
noncomputable def selfAdjointProdEquiv (A : Type*) [CStarAlgebra A] :
    (selfAdjoint A × selfAdjoint A) ≃ₗ[ℝ] A where
  toFun p := (p.1 : A) + Complex.I • (p.2 : A)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, smul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    change (r : ℂ) • (p.1 : A) + Complex.I • ((r : ℂ) • (p.2 : A)) =
      (r : ℂ) • (p.1 : A) + (r : ℂ) • (Complex.I • (p.2 : A))
    rw [smul_comm]
  invFun x := (ℜ x, ℑ x)
  left_inv p := by
    ext : 1
    · apply Subtype.ext
      have h1 : (ℜ ((p.1 : A) + Complex.I • (p.2 : A)) : A) =
          (ℜ (p.1 : A) : A) + (ℜ (Complex.I • (p.2 : A)) : A) := by
        rw [map_add, AddSubgroup.coe_add]
      have h2 : (ℜ (Complex.I • (p.2 : A)) : A) = 0 := by
        have hre : (ℜ (Complex.I • (p.2 : A)) : A) =
            ((2 : ℂ)⁻¹) • (Complex.I • (p.2 : A) + star (Complex.I • (p.2 : A))) := by
          rw [realPart_apply_coe, ← Complex.coe_smul]
          push_cast
          rfl
        rw [hre, star_smul, Complex.star_def, Complex.conj_I, p.2.2.star_eq, neg_smul,
          add_neg_cancel, smul_zero]
      rw [h1, h2, add_zero, p.1.2.coe_realPart]
    · apply Subtype.ext
      have h1 : (ℑ ((p.1 : A) + Complex.I • (p.2 : A)) : A) =
          (ℑ (p.1 : A) : A) + (ℑ (Complex.I • (p.2 : A)) : A) := by
        rw [map_add, AddSubgroup.coe_add]
      have h2 : (ℑ (p.1 : A) : A) = 0 := by
        rw [imaginaryPart_apply_coe, p.1.2.star_eq, sub_self, smul_zero, smul_zero]
      have h3 : (ℑ (Complex.I • (p.2 : A)) : A) = (p.2 : A) := by
        have him : (ℑ (Complex.I • (p.2 : A)) : A) =
            (-Complex.I * (2 : ℂ)⁻¹) •
              (Complex.I • (p.2 : A) - star (Complex.I • (p.2 : A))) := by
          rw [imaginaryPart_apply_coe, ← Complex.coe_smul, smul_smul]
          push_cast
          rfl
        rw [him, star_smul, Complex.star_def, Complex.conj_I, p.2.2.star_eq, neg_smul,
          sub_neg_eq_add, ← two_smul ℂ (Complex.I • (p.2 : A)), smul_smul, smul_smul]
        have hcoeff : -Complex.I * (2 : ℂ)⁻¹ * 2 * Complex.I = 1 := by
          ring_nf
          simp [Complex.I_sq]
        rw [hcoeff, one_smul]
      rw [h1, h2, zero_add, h3]
  right_inv x := realPart_add_I_smul_imaginaryPart x

variable {A : Type*} [CStarAlgebra A]

/-- Evaluation formula for `selfAdjointProdEquiv`. -/
@[simp, grind =]
theorem selfAdjointProdEquiv_apply (p : selfAdjoint A × selfAdjoint A) :
    selfAdjointProdEquiv A p = (p.1 : A) + Complex.I • (p.2 : A) := by
  rfl

/-- Inverse evaluation formula for `selfAdjointProdEquiv`. -/
@[simp, grind =]
theorem selfAdjointProdEquiv_symm_apply (x : A) :
    (selfAdjointProdEquiv A).symm x = (ℜ x, ℑ x) := by
  rfl

/-- A unital $C^*$-algebra $A$ is finite-dimensional over $\mathbb{C}$ if and only if its
self-adjoint part $\mathfrak{sa}(A)$ is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_complex_iff_selfAdjoint :
    FiniteDimensional ℂ A ↔ FiniteDimensional ℝ (selfAdjoint A) := by
  constructor
  · intro hA
    have : FiniteDimensional ℝ A := Module.Finite.trans ℂ A
    have : FiniteDimensional ℝ (selfAdjoint A × selfAdjoint A) :=
      Module.Finite.equiv (selfAdjointProdEquiv A).symm
    exact Module.Finite.of_surjective (LinearMap.fst ℝ (selfAdjoint A) (selfAdjoint A))
      Prod.fst_surjective
  · intro hsa
    have : FiniteDimensional ℝ A := Module.Finite.equiv (selfAdjointProdEquiv A)
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ A

private theorem state_apply_star_eq [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (a : A) :
    star (ν a) = ν (star a) := by
  obtain ⟨ω, _, hω⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hν
  rw [← hω]
  exact (map_star ω a).symm

/-- **Corollary 2.2 (`\label{c:dom}`, `main3.tex:281-287`)**: If $(A, L)$ is a compact quantum
metric space (`IsClosedLSeminorm L`), then $A$ is finite-dimensional over $\mathbb{C}$ if and
only if $\mathrm{dom}(L) = \mathfrak{sa}(A)$. -/
theorem finiteDimensional_iff_selfAdjointDomain_eq_top [PartialOrder A] [StarOrderedRing A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    FiniteDimensional ℂ A ↔ selfAdjointDomain L = ⊤ := by
  have hcl_sa : IsClosed (selfAdjoint A : Set A) := isClosed_eq continuous_star continuous_id
  have : CompleteSpace (selfAdjoint A) := hcl_sa.completeSpace_coe
  let K : Submodule ℝ (selfAdjoint A) :=
    kerSubmodule (selfAdjointDomain L) (selfAdjointSeminorm L)
  have hK_eq : K = Submodule.span ℝ {(1 : selfAdjoint A)} := by
    ext a
    rw [mem_kerSubmodule_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ha, hLa⟩
      rw [selfAdjointSeminorm_apply] at hLa
      have ha_lt : L (a : A) < ⊤ := mem_selfAdjointDomain_iff.mp ha
      have h0 : L (a : A) = 0 :=
        ((ENNReal.toReal_eq_zero_iff (L (a : A))).mp hLa).resolve_right ha_lt.ne
      rcases (hL.eq_zero_iff_selfAdjoint a).mp h0 with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      have h0 : L ((r • (1 : selfAdjoint A) : selfAdjoint A) : A) = 0 :=
        (hL.eq_zero_iff_selfAdjoint _).mpr ⟨r, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_selfAdjointDomain_iff, h0]
        exact ENNReal.zero_lt_top
      · rw [selfAdjointSeminorm_apply]
        change (L ((r • (1 : selfAdjoint A) : selfAdjoint A) : A)).toReal = 0
        rw [h0, ENNReal.toReal_zero]
  have : FiniteDimensional ℝ K := by
    rw [hK_eq]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hcomp : IsCompact (Submodule.Quotient.mk (p := K) ''
      {a : selfAdjoint A | ∃ ha : a ∈ selfAdjointDomain L, selfAdjointSeminorm L ⟨a, ha⟩ ≤ 1}) := by
    by_cases hnt : Nontrivial A
    · obtain ⟨ν, hν⟩ := TauCeti.stateSpace_nonempty (A := A)
      have htb : TotallyBounded (L.centeredSelfAdjointUnitBall ν) :=
        L.totallyBounded_of_isCompactQuantumMetric hL.isCompactQuantumMetric hν
      have hvan : L.VanishesOnScalars := by
        rw [CStarAlgebra.ExtendedLipSeminorm.vanishesOnScalars_iff]
        exact (hL.eq_zero_iff_selfAdjoint 1).mpr ⟨1, by simp⟩
      have hcenter_eq : L.centeredSelfAdjointUnitBall ν =
          L.selfAdjointUnitBall ∩ {b : A | ν b = 0} := by
        ext b
        simp only [CStarAlgebra.ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff,
          Set.mem_inter_iff, CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, ⟨hsa, hle⟩, rfl⟩
          have hreal : star (ν a) = ν a := by
            rw [state_apply_star_eq hν, hsa.star_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change star (a - ν a • (1 : A)) = a - ν a • (1 : A)
            rw [star_sub, star_smul, star_one, hsa.star_eq, hreal]
          · rw [L.map_sub_smul_one hvan]
            exact hle
          · rw [map_sub, map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hν, mul_one,
              sub_self]
        · rintro ⟨⟨hsa, hle⟩, hνb⟩
          exact ⟨b, ⟨hsa, hle⟩, by simp [hνb]⟩
      have hcenter_cl : IsClosed (L.centeredSelfAdjointUnitBall ν) := by
        rw [hcenter_eq]
        exact hL.isClosed_selfAdjointUnitBall.inter
          (isClosed_eq (WeakDual.toStrongDual ν).continuous continuous_const)
      have hcenter_comp : IsCompact (L.centeredSelfAdjointUnitBall ν) :=
        isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, hcenter_cl.isComplete⟩
      let S : Set (selfAdjoint A) := ((↑) : selfAdjoint A → A) ⁻¹' L.centeredSelfAdjointUnitBall ν
      have hS_comp : IsCompact S :=
        (hcl_sa.isClosedEmbedding_subtypeVal).isCompact_preimage hcenter_comp
      have himg_eq :
          Submodule.Quotient.mk (p := K) ''
            {a : selfAdjoint A | ∃ ha : a ∈ selfAdjointDomain L,
              selfAdjointSeminorm L ⟨a, ha⟩ ≤ 1} =
          Submodule.Quotient.mk (p := K) '' S := by
        ext q
        simp only [Set.mem_image, Set.mem_ofPred_eq, S, Set.mem_preimage]
        constructor
        · rintro ⟨a, ⟨ha, hle⟩, rfl⟩
          have ha_lt : L (a : A) < ⊤ := mem_selfAdjointDomain_iff.mp ha
          have hLle : L (a : A) ≤ 1 := by
            rw [selfAdjointSeminorm_apply] at hle
            exact (ENNReal.toReal_le_toReal ha_lt.ne ENNReal.one_ne_top).mp (by simpa using hle)
          have hreal : star (ν (a : A)) = ν (a : A) := by
            rw [state_apply_star_eq hν, a.2.star_eq]
          have hre_eq : ((ν (a : A)).re : ℂ) = ν (a : A) :=
            Complex.conj_eq_iff_re.mp hreal
          let r : ℝ := (ν (a : A)).re
          refine ⟨a - r • (1 : selfAdjoint A), ?_, ?_⟩
          · rw [CStarAlgebra.ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff]
            refine ⟨(a : A), ⟨a.2, hLle⟩, ?_⟩
            change (a : A) - ν (a : A) • (1 : A) = (a : A) - (r : ℂ) • (1 : A)
            rw [hre_eq]
          · rw [Submodule.Quotient.eq]
            have hsub : (a - r • (1 : selfAdjoint A)) - a = (-r) • (1 : selfAdjoint A) := by
              rw [neg_smul]
              abel
            rw [hsub, hK_eq, Submodule.mem_span_singleton]
            exact ⟨-r, rfl⟩
        · rintro ⟨a, ha_mem, rfl⟩
          rw [hcenter_eq] at ha_mem
          have hLle : L (a : A) ≤ 1 := ha_mem.1.2
          have hLlt : L (a : A) < ⊤ := hLle.trans_lt ENNReal.one_lt_top
          refine ⟨a, ⟨mem_selfAdjointDomain_iff.mpr hLlt, ?_⟩, rfl⟩
          rw [selfAdjointSeminorm_apply]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top hLle).trans_eq ENNReal.toReal_one
      rw [himg_eq]
      exact hS_comp.image continuous_quot_mk
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact (Set.toFinite _).isCompact
  rw [finiteDimensional_complex_iff_selfAdjoint]
  exact finiteDimensional_iff_domain_eq_top (selfAdjointDomain L) (selfAdjointSeminorm L)
    hL.dense_selfAdjointDomain hcomp

/-- **Corollary 2.2 (complex domain version)**: If $(A, L)$ is a compact quantum
metric space (`IsClosedLSeminorm L`), then $A$ is finite-dimensional over $\mathbb{C}$ if and
only if `L.lipschitzSubmodule = ⊤`. -/
theorem finiteDimensional_iff_lipschitzSubmodule_eq_top [PartialOrder A] [StarOrderedRing A]
    {L : CStarAlgebra.ExtendedLipSeminorm A} (hL : IsClosedLSeminorm L) :
    FiniteDimensional ℂ A ↔ L.lipschitzSubmodule = ⊤ := by
  rw [finiteDimensional_iff_selfAdjointDomain_eq_top hL]
  constructor
  · intro h
    ext a
    simp only [Submodule.mem_top, iff_true,
      CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff]
    have hre : L (ℜ a : A) < ⊤ :=
      mem_selfAdjointDomain_iff.mp (h.symm ▸ Submodule.mem_top)
    have him : L (ℑ a : A) < ⊤ :=
      mem_selfAdjointDomain_iff.mp (h.symm ▸ Submodule.mem_top)
    rw [← realPart_add_I_smul_imaginaryPart a]
    refine (L.map_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hre, ?_⟩)
    rw [L.map_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top him
  · intro h
    ext a
    simp only [Submodule.mem_top, iff_true, mem_selfAdjointDomain_iff]
    exact CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff.mp
      (h.symm ▸ Submodule.mem_top)

end Corollary2_2

/-! ### Lemma 2.3: Pointwise convergence of conditional expectations -/

section Lemma2_3

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Lemma 2.3 (`\label{l:af-domain}`, `main3.tex:293-311`)**: For a unital AF-algebra
$A = \overline{\bigcup_n A_n}$ with conditional expectations $E_n : A \to A_n$, we have
$\lim_{n \to \infty} \|a - E_n(a)\|_A = 0$ for every $a \in A$. -/
theorem tendsto_norm_sub_expectation_zero
    (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq)
    (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype) (a : A) :
    Filter.Tendsto (fun n : ℕ ↦ ‖a - (E n a : A)‖) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨aN, haN_ball, haN_mem⟩ := Metric.dense_iff.mp hdense a (ε / 2) (half_pos hε)
  rcases Set.mem_iUnion.mp haN_mem with ⟨N, haN_seq⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at haN_ball
  refine ⟨N, fun n hn ↦ ?_⟩
  have haN_n : aN ∈ seq n := hmono hn haN_seq
  have hfix : (E n aN : A) = aN := by
    simpa using congrArg Subtype.val ((E n).map_inclusion ⟨aN, haN_n⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖a - (E n a : A)‖
    _ = ‖(a - aN) + (aN - (E n a : A))‖ := by congr 1; abel
    _ ≤ ‖a - aN‖ + ‖aN - (E n a : A)‖ := norm_add_le _ _
    _ = ‖a - aN‖ + ‖(E n (aN - a) : A)‖ := by
        rw [map_sub, Subalgebra.coe_sub, hfix]
    _ ≤ ‖a - aN‖ + ‖aN - a‖ := by
        gcongr
        exact (E n).norm_map_le (aN - a)
    _ = ‖a - aN‖ + ‖a - aN‖ := by rw [norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add haN_ball haN_ball
    _ = ε := add_halves ε

end Lemma2_3

/-! ### Theorem 2.4: Non-equivalent AF Lip-seminorms -/

section Theorem2_4

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The weight sequence $\beta_a(n) = \|a - E_n(a)\|_A$ from Theorem 2.4 (`\label{t:af-domain}`,
`main3.tex:320`). -/
noncomputable def betaSeq (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (a : A) (n : ℕ) : ℝ :=
  ‖a - (E n a : A)‖

/-- Evaluation formula for `betaSeq`. -/
@[simp, grind =]
theorem betaSeq_apply (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (a : A) (n : ℕ) :
    betaSeq seq E a n = ‖a - (E n a : A)‖ := by
  rfl

/-- The squared weight sequence $\beta_a^\infty(n) = \|a - E_n(a)\|_A^2$ from Theorem 2.4
(`\label{t:af-domain}`, `main3.tex:320`). -/
noncomputable def betaInftySeq (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (a : A) (n : ℕ) : ℝ :=
  ‖a - (E n a : A)‖ ^ 2

/-- Evaluation formula for `betaInftySeq`. -/
@[simp, grind =]
theorem betaInftySeq_apply (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    (a : A) (n : ℕ) :
    betaInftySeq seq E a n = ‖a - (E n a : A)‖ ^ 2 := by
  rfl

/-- If $a \notin \bigcup_n A_n$, then $\beta_a(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem betaSeq_pos (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) (n : ℕ) :
    0 < betaSeq seq E a n := by
  rw [betaSeq_apply, norm_pos_iff, sub_ne_zero]
  intro heq
  exact ha (Set.mem_iUnion.mpr ⟨n, heq ▸ (E n a).2⟩)

/-- If $a \notin \bigcup_n A_n$, then $\beta_a^\infty(n) > 0$ for all $n \in \mathbb{N}$. -/
theorem betaInftySeq_pos (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) (n : ℕ) :
    0 < betaInftySeq seq E a n :=
  sq_pos_of_pos (betaSeq_pos seq E ha n)

/-- The sequence $\beta_a(n)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_betaSeq_zero (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype) (a : A) :
    Filter.Tendsto (betaSeq seq E a) Filter.atTop (nhds 0) :=
  tendsto_norm_sub_expectation_zero seq hmono hdense E a

/-- The sequence $\beta_a^\infty(n)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_betaInftySeq_zero (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype) (a : A) :
    Filter.Tendsto (betaInftySeq seq E a) Filter.atTop (nhds 0) := by
  have hfun : betaInftySeq seq E a = fun n ↦ (betaSeq seq E a n) ^ 2 := rfl
  rw [hfun]
  simpa using (tendsto_betaSeq_zero seq hmono hdense E a).pow 2

/-- **Theorem 2.4 (`\label{t:af-domain}`, `main3.tex:322`)**: For $a \notin \bigcup_n A_n$,
$L_{\beta_a}(a) = 1$. -/
theorem afLipSeminorm_betaSeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    afLipSeminorm seq E (betaSeq seq E a) a = 1 := by
  rw [afLipSeminorm_apply]
  have hterm : ∀ n : ℕ,
      (‖a - (E n a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (betaSeq seq E a n) = 1 := by
    intro n
    have hpos : 0 < ‖a - (E n a : A)‖ := betaSeq_pos seq E ha n
    rw [betaSeq_apply, ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  simp_rw [hterm]
  exact ciSup_const

/-- **Theorem 2.4 (`\label{t:af-domain}`, `main3.tex:325`)**: For $a \notin \bigcup_n A_n$,
$L_{\beta_a^\infty}(a) = \infty$. -/
theorem afLipSeminorm_betaInftySeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    afLipSeminorm seq E (betaInftySeq seq E a) a = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have hε : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_betaSeq_zero seq hmono hdense E a)) _ hε
  have hpos : 0 < ‖a - (E N a : A)‖ := betaSeq_pos seq E ha N
  have hlt : ‖a - (E N a : A)‖ < ((M : ℝ) + 1)⁻¹ := by
    have hdist := hN N le_rfl
    rw [betaSeq_apply, Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    exact hdist
  have hinv_le : (M : ℝ) ≤ ‖a - (E N a : A)‖⁻¹ := by
    have h1 : (M : ℝ) + 1 < ‖a - (E N a : A)‖⁻¹ :=
      (lt_inv_comm₀ hpos (by positivity)).mp hlt
    linarith
  calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (‖a - (E N a : A)‖⁻¹) := ENNReal.ofReal_le_ofReal hinv_le
    _ = (‖a - (E N a : A)‖₊ : ℝ≥0∞) / ENNReal.ofReal (betaInftySeq seq E a N) := by
        rw [betaInftySeq_apply, sq, ENNReal.ofReal_mul hpos.le, ENNReal.coe_nnreal_eq, coe_nnNorm,
          ENNReal.ofReal_inv_of_pos hpos, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne') (Or.inl ENNReal.ofReal_ne_top),
          mul_comm (ENNReal.ofReal ‖a - (E N a : A)‖)⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, mul_one]
    _ ≤ afLipSeminorm seq E (betaInftySeq seq E a) a :=
        div_le_afLipSeminorm seq E (betaInftySeq seq E a) a N

/-- For $a \notin \bigcup_n A_n$, $a$ belongs to the complex Lipschitz domain of $L_{\beta_a}$. -/
theorem mem_lipschitzSubmodule_betaSeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    a ∈ (afLipSeminorm seq E (betaSeq seq E a)).lipschitzSubmodule := by
  rw [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff,
    afLipSeminorm_betaSeq_self seq E ha]
  exact ENNReal.one_lt_top

/-- For $a \notin \bigcup_n A_n$, $a$ does not belong to the complex Lipschitz domain of
$L_{\beta_a^\infty}$. -/
theorem not_mem_lipschitzSubmodule_betaInftySeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    a ∉ (afLipSeminorm seq E (betaInftySeq seq E a)).lipschitzSubmodule := by
  rw [CStarAlgebra.ExtendedLipSeminorm.mem_lipschitzSubmodule_iff,
    afLipSeminorm_betaInftySeq_self seq hmono hdense E ha]
  exact lt_irrefl ⊤

/-- Self-adjoint domain version of `mem_lipschitzSubmodule_betaSeq_self` (`\label{t:af-domain}`,
`main3.tex:327`). -/
theorem mem_selfAdjointDomain_betaSeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : selfAdjoint A} (ha : (a : A) ∉ ⋃ n : ℕ, (seq n : Set A)) :
    a ∈ selfAdjointDomain (afLipSeminorm seq E (betaSeq seq E (a : A))) := by
  rw [mem_selfAdjointDomain_iff, afLipSeminorm_betaSeq_self seq E ha]
  exact ENNReal.one_lt_top

/-- Self-adjoint domain version of `not_mem_lipschitzSubmodule_betaInftySeq_self`
(`\label{t:af-domain}`, `main3.tex:327`). -/
theorem not_mem_selfAdjointDomain_betaInftySeq_self (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : selfAdjoint A} (ha : (a : A) ∉ ⋃ n : ℕ, (seq n : Set A)) :
    a ∉ selfAdjointDomain (afLipSeminorm seq E (betaInftySeq seq E (a : A))) := by
  rw [mem_selfAdjointDomain_iff, afLipSeminorm_betaInftySeq_self seq hmono hdense E ha]
  exact lt_irrefl ⊤

/-- For $a \notin \bigcup_n A_n$, the Lipschitz domains of $L_{\beta_a}$ and $L_{\beta_a^\infty}$
are distinct. -/
theorem lipschitzSubmodule_betaSeq_ne_betaInftySeq (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    (afLipSeminorm seq E (betaSeq seq E a)).lipschitzSubmodule ≠
      (afLipSeminorm seq E (betaInftySeq seq E a)).lipschitzSubmodule := by
  intro heq
  exact not_mem_lipschitzSubmodule_betaInftySeq_self seq hmono hdense E ha
    (heq ▸ mem_lipschitzSubmodule_betaSeq_self seq E ha)

/-- **Theorem 2.4 (`\label{t:af-domain}`, `main3.tex:327`)**: For $a \notin \bigcup_n A_n$,
$L_{\beta_a}$ and $L_{\beta_a^\infty}$ are not equivalent. -/
theorem not_equivalentLipSeminorm_betaSeq_betaInftySeq (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (hmono : Monotone seq) (hdense : Dense (⋃ n : ℕ, (seq n : Set A)))
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {a : A} (ha : a ∉ ⋃ n : ℕ, (seq n : Set A)) :
    ¬ EquivalentLipSeminorm
        (afLipSeminorm seq E (betaSeq seq E a))
        (afLipSeminorm seq E (betaInftySeq seq E a)) :=
  fun heq ↦ lipschitzSubmodule_betaSeq_ne_betaInftySeq seq hmono hdense E ha
    heq.lipschitzSubmodule_eq

end Theorem2_4

end Papers.arxiv_2402_05520
