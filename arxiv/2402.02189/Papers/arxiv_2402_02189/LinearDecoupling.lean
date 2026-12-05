module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.ChannelModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Section VI Linear Interference Alignment, Bounded Seed, and Measurable Zero-Forcing

Formalizes Section VI linear IA coding algebra, asymptotic DoF limits, deterministic bounded
IA seed existence, measurable Moore–Penrose zero-forcing receive filters, good-fading truncation
sets, and post-zero-forcing Gaussian noise second moments for `arXiv:2402.02189v1`.
-/

public section

namespace Papers.arxiv_2402_02189

open MeasureTheory Filter ProbabilityTheory InformationTheory
open scoped BigOperators Topology ENNReal Matrix

/-! ### 1. Section VI Linear IA Algebraic Coding Scheme & Asymptotic Limits -/

section IACodingScheme

variable {K T Γ η : ℕ}

/-- **Section VI (`\label{eq:X}`, line 520)**: Transmitter $q$'s precoded block input
$\mathbf{X}_q$. -/
def iaTransmitVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (q : Fin K) : Fin T → ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ 0 < G p q),
    (matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩).mulVec (b p q)

/-- Definitional unfolding of `iaTransmitVec`. -/
lemma iaTransmitVec_def (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (q : Fin K) :
    iaTransmitVec N G ι X_var b q =
      ∑ p ∈ Finset.univ.filter (fun p ↦ 0 < G p q),
        (matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩).mulVec (b p q) := by rfl

/-- **Desired signal term in Section VI (`\label{eq:Yp}`, line 526)**:
$\sum_{\{q : \mathbf{G}[p, q] > 0\}} \mathbf{H}_{p, q} \mathbf{U}_{\mathbf{G}[p, q]}
  \mathbf{b}_{p, q}$. -/
def iaDesiredSignalVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) : Fin T → ℂ :=
  ∑ q ∈ Finset.univ.filter (fun q ↦ 0 < G p q),
    (diagH X_var p q * matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩).mulVec (b p q)

/-- Definitional unfolding of `iaDesiredSignalVec`. -/
lemma iaDesiredSignalVec_def (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) :
    iaDesiredSignalVec N G ι X_var b p =
      ∑ q ∈ Finset.univ.filter (fun q ↦ 0 < G p q),
        (diagH X_var p q * matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩).mulVec
          (b p q) := by rfl

/-- **Interference term in Section VI (`\label{eq:Yp}`, line 526)**:
$\sum_{\{q : \mathbf{N}[p, q] = 1\}} \sum_{\{p' : p' \neq p,\ \mathbf{G}[p', q] > 0\}}
  \mathbf{H}_{p, q} \mathbf{U}_{\mathbf{G}[p', q]} \mathbf{b}_{p', q}$. -/
def iaInterferenceVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) : Fin T → ℂ :=
  ∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1),
    ∑ p' ∈ Finset.univ.filter (fun p' ↦ p' ≠ p ∧ 0 < G p' q),
      (diagH X_var p q * matrixU N G ι X_var ⟨G p' q, entry_lt_maxSymbol G p' q⟩).mulVec (b p' q)

/-- Definitional unfolding of `iaInterferenceVec`. -/
lemma iaInterferenceVec_def (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) :
    iaInterferenceVec N G ι X_var b p =
      ∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1),
        ∑ p' ∈ Finset.univ.filter (fun p' ↦ p' ≠ p ∧ 0 < G p' q),
          (diagH X_var p q * matrixU N G ι X_var ⟨G p' q, entry_lt_maxSymbol G p' q⟩).mulVec
            (b p' q) := by rfl

/-- **Section VI (`\label{eq:Yp}`, line 526)**: Decomposition of $\mathbf{Y}_p$ into desired signal,
interference, and noise. -/
theorem iaChannelOutput_eq_desired_add_interference_add_noise
    {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (Z : Fin K → Fin T → ℂ) (p : Fin K) :
    channelOutput N (fun r q t ↦ X_var t (.inl (r, q))) (iaTransmitVec N G ι X_var b) Z p =
      iaDesiredSignalVec N G ι X_var b p + iaInterferenceVec N G ι X_var b p + Z p := by
  rw [channelOutput_eq_diagH_mulVec]; congr 1
  have hsum :
      (∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1),
        (diagH X_var p q).mulVec (iaTransmitVec N G ι X_var b q)) =
      (∑ q ∈ Finset.univ.filter (fun q ↦ N p q = 1),
        (if 0 < G p q then
          (diagH X_var p q * matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩).mulVec (b p q)
        else 0)) + iaInterferenceVec N G ι X_var b p := by
    rw [iaInterferenceVec_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [iaTransmitVec_def, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
    have hfilter_erase :
        (Finset.univ.filter (fun p' : Fin K ↦ 0 < G p' q)).erase p =
          Finset.univ.filter (fun p' : Fin K ↦ p' ≠ p ∧ 0 < G p' q) := by ext p'; simp
    rw [← hfilter_erase]
    by_cases hpos : 0 < G p q
    · rw [ite_eq_left hpos]
      exact (Finset.add_sum_erase _
        (fun p' : Fin K ↦
          (diagH X_var p q * matrixU N G ι X_var ⟨G p' q, entry_lt_maxSymbol G p' q⟩).mulVec
            (b p' q))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpos⟩)).symm
    · have hp_notMem : p ∉ Finset.univ.filter (fun p' : Fin K ↦ 0 < G p' q) := by simp [hpos]
      rw [ite_eq_right hpos, zero_add, Finset.erase_eq_of_notMem hp_notMem]
  rw [hsum]; congr 1
  rw [← Finset.sum_filter, iaDesiredSignalVec_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun hpos ↦ ⟨hG.conn_eq_one_of_pos hN hMN hpos, hpos⟩⟩

/-- The desired signal vector `iaDesiredSignalVec` equals $\mathbf{D}_p \mathbf{b}_p$. -/
theorem iaDesiredSignalVec_eq_matrixD_mulVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) :
    iaDesiredSignalVec N G ι X_var b p =
      (matrixD N G ι X_var p).mulVec (fun qα ↦ b p qα.1.1 qα.2) := by
  ext t
  simp only [iaDesiredSignalVec_def, Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_subtype (Finset.univ.filter fun q : Fin K ↦ 0 < G p q)
    (fun q ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))
    (fun q ↦ ∑ α : Fin Γ → Fin η,
      (diagH X_var p q * matrixU N G ι X_var ⟨G p q, entry_lt_maxSymbol G p q⟩) t α * b p q α)

private lemma sum_mul_fiber_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : J → ℂ) (φ : I → J) (c : I → ℂ) :
    (∑ j : J, M j * ∑ i : I, if φ i = j then c i else 0) = ∑ i : I, M (φ i) * c i := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Aggregated interference coefficient vector in the column basis of $\mathbf{I}_p$. -/
def iaInterferenceCoeff (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K)
    (gβ : InterferenceColIndex N G p Γ η) : ℂ :=
  ∑ i : Σ (q : {q : Fin K // N p q = 1}),
      {p' : Fin K // p' ≠ p ∧ 0 < G p' q.1} × (Fin Γ → Fin η),
    if (⟨G i.2.1.1 i.1.1,
          (mem_conflictLinks_and_submatrixSymbols_of_interference
            i.1.2 i.2.1.2.1 i.2.1.2.2).2⟩,
        shiftExponent ι ⟨(p, i.1.1),
          (mem_conflictLinks_and_submatrixSymbols_of_interference
            i.1.2 i.2.1.2.1 i.2.1.2.2).1⟩ i.2.2) = gβ
    then b i.2.1.1 i.1.1 i.2.2 else 0

/-- Definitional unfolding of `iaInterferenceCoeff`. -/
lemma iaInterferenceCoeff_def (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K)
    (gβ : InterferenceColIndex N G p Γ η) :
    iaInterferenceCoeff N G ι b p gβ =
      ∑ i : Σ (q : {q : Fin K // N p q = 1}),
          {p' : Fin K // p' ≠ p ∧ 0 < G p' q.1} × (Fin Γ → Fin η),
        if (⟨G i.2.1.1 i.1.1,
              (mem_conflictLinks_and_submatrixSymbols_of_interference
                i.1.2 i.2.1.2.1 i.2.1.2.2).2⟩,
            shiftExponent ι ⟨(p, i.1.1),
              (mem_conflictLinks_and_submatrixSymbols_of_interference
                i.1.2 i.2.1.2.1 i.2.1.2.2).1⟩ i.2.2) = gβ
        then b i.2.1.1 i.1.1 i.2.2 else 0 := by rfl

/-- **Interference alignment into $\mathbf{I}_p$**:
$\mathrm{iaInterferenceVec} = \mathbf{I}_p \cdot \mathrm{iaInterferenceCoeff}$. -/
theorem iaInterferenceVec_eq_matrixI_mulVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) :
    iaInterferenceVec N G ι X_var b p =
      (matrixI N G ι X_var p).mulVec (iaInterferenceCoeff N G ι b p) := by
  ext t
  let I := Σ (q : {q : Fin K // N p q = 1}),
    {p' : Fin K // p' ≠ p ∧ 0 < G p' q.1} × (Fin Γ → Fin η)
  let φ : I → InterferenceColIndex N G p Γ η := fun i ↦
    (⟨G i.2.1.1 i.1.1,
        (mem_conflictLinks_and_submatrixSymbols_of_interference
          i.1.2 i.2.1.2.1 i.2.1.2.2).2⟩,
      shiftExponent ι ⟨(p, i.1.1),
        (mem_conflictLinks_and_submatrixSymbols_of_interference
          i.1.2 i.2.1.2.1 i.2.1.2.2).1⟩ i.2.2)
  let c : I → ℂ := fun i ↦ b i.2.1.1 i.1.1 i.2.2
  rw [show ((matrixI N G ι X_var p).mulVec (iaInterferenceCoeff N G ι b p)) t =
      ∑ i : I, matrixI N G ι X_var p t (φ i) * c i from
    sum_mul_fiber_sum (matrixI N G ι X_var p t) φ c]
  simp only [I, φ, c, Fintype.sum_sigma, Fintype.sum_prod_type, iaInterferenceVec_def,
    Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_subtype (Finset.univ.filter fun q : Fin K ↦ N p q = 1)
    (fun q ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_subtype (Finset.univ.filter fun p' : Fin K ↦ p' ≠ p ∧ 0 < G p' q.1)
    (fun p' ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p')))]
  refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) ?_
  exact diagH_mul_matrixU_apply N G ι X_var ⟨G p'.1 q.1, entry_lt_maxSymbol G p'.1 q.1⟩
    (mem_conflictLinks_and_submatrixSymbols_of_interference q.2 p'.2.1 p'.2.2).1 t α

/-- **Combined signal-and-interference representation (`\label{eq:signal_interference2}`)**:
$\mathrm{iaDesiredSignalVec} + \mathrm{iaInterferenceVec} =
  \boldsymbol{\Lambda}_p [\mathbf{b}_p; \mathrm{iaInterferenceCoeff}]$. -/
theorem iaDesiredAddInterference_eq_lambdaMatrix_mulVec (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ) (p : Fin K) :
    iaDesiredSignalVec N G ι X_var b p + iaInterferenceVec N G ι X_var b p =
      (lambdaMatrix N G ι X_var p).mulVec
        (Sum.elim (fun qα ↦ b p qα.1.1 qα.2) (iaInterferenceCoeff N G ι b p)) := by
  rw [iaDesiredSignalVec_eq_matrixD_mulVec, iaInterferenceVec_eq_matrixI_mulVec]
  ext t
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  rfl

private lemma linearMap_apply_eq_dotProduct {T : ℕ} (φ : (Fin T → ℂ) →ₗ[ℂ] ℂ) (y : Fin T → ℂ) :
    dotProduct (fun t : Fin T ↦ φ (Pi.single t 1)) y = φ y := by
  have hy : (∑ t : Fin T, y t • Pi.single t (1 : ℂ)) = y := by ext t'; simp [Pi.single_apply]
  conv_rhs => rw [← hy, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, mul_comm]

/-- **Zero-Forcing Linear Decoupling Theorem**: Existence of non-zero linear zero-forcing
filter vectors when $\boldsymbol{\Lambda}_p$ has full column rank. -/
theorem exists_iaZeroForcingFilters {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (X_var : Fin T → IAVar K Γ (maxSymbol G) → ℂ)
    (p : Fin K) (hinj : Function.Injective (lambdaMatrix N G ι X_var p (η := η)).mulVec) :
    ∃ zfFilter : SignalColIndex G p Γ η → (Fin T → ℂ),
      (∀ s : SignalColIndex G p Γ η, zfFilter s ≠ 0) ∧
      (∀ (s : SignalColIndex G p Γ η) (b : Fin K → Fin K → (Fin Γ → Fin η) → ℂ)
        (Z : Fin K → Fin T → ℂ),
        dotProduct (zfFilter s)
          (channelOutput N (fun r q t ↦ X_var t (.inl (r, q)))
            (iaTransmitVec N G ι X_var b) Z p) =
          b p s.1.1 s.2 + dotProduct (zfFilter s) (Z p)) := by
  classical
  let A := lambdaMatrix N G ι X_var p (η := η)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  have hg_apply : ∀ w : LambdaColIndex N G p Γ η → ℂ, g (A.mulVec w) = w :=
    fun w ↦ congrFun (congrArg DFunLike.coe hg) w
  let φ (s : SignalColIndex G p Γ η) : (Fin T → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (Sum.inl s)).comp g
  let zfFilter (s : SignalColIndex G p Γ η) : Fin T → ℂ := fun t ↦ φ s (Pi.single t 1)
  refine ⟨zfFilter, fun s hs0 ↦ ?_, fun s b Z ↦ ?_⟩
  · have h1 : dotProduct (zfFilter s) (A.mulVec (Pi.single (Sum.inl s) 1)) = 1 := by
      rw [linearMap_apply_eq_dotProduct (φ s)]; dsimp [φ]; rw [hg_apply, Pi.single_eq_same]
    rw [hs0, zero_dotProduct] at h1; exact zero_ne_one h1
  · rw [iaChannelOutput_eq_desired_add_interference_add_noise hN hMN hG,
      iaDesiredAddInterference_eq_lambdaMatrix_mulVec, dotProduct_add,
      linearMap_apply_eq_dotProduct (φ s)]
    congr 1; dsimp [φ, A]; rw [hg_apply]; rfl

/-- **Section VI (line 514)**: The Section VI blocklength
$\mathsf{T} = \eta^\Gamma \|\mathbf{G}[p_{\max}, :]\|_0 + (\eta + 1)^\Gamma g^{(p_{\max})}$. -/
def pMaxBlockLength (N G : Matrix (Fin K) (Fin K) ℕ) (p_max : Fin K) (Γ η : ℕ) : ℕ :=
  rowL0Norm G p_max * η ^ Γ + gCount N G p_max * (η + 1) ^ Γ

/-- Definitional unfolding of `pMaxBlockLength`. -/
lemma pMaxBlockLength_def (N G : Matrix (Fin K) (Fin K) ℕ) (p_max : Fin K) (Γ η : ℕ) :
    pMaxBlockLength N G p_max Γ η =
      rowL0Norm G p_max * η ^ Γ + gCount N G p_max * (η + 1) ^ Γ := by rfl

/-- Worst-case Section VI blocklength across all receivers `p : Fin K`:
$\max_{p \in [\mathsf{K}]} \{ \|\mathbf{G}[p, :]\|_0 \eta^\Gamma +
  g^{(p)} (\eta + 1)^\Gamma \}$. -/
def maxColBlockLength (N G : Matrix (Fin K) (Fin K) ℕ) (Γ η : ℕ) : ℕ :=
  Finset.univ.sup fun p : Fin K ↦ rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ

/-- Definitional unfolding of `maxColBlockLength`. -/
lemma maxColBlockLength_def (N G : Matrix (Fin K) (Fin K) ℕ) (Γ η : ℕ) :
    maxColBlockLength N G Γ η =
      Finset.univ.sup fun p : Fin K ↦ rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ := by rfl

/-- Every receiver `p`'s Section VI column count is bounded above by `maxColBlockLength N G Γ η`. -/
theorem le_maxColBlockLength (N G : Matrix (Fin K) (Fin K) ℕ) (Γ η : ℕ) (p : Fin K) :
    rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ ≤ maxColBlockLength N G Γ η :=
  Finset.le_sup (f := fun p : Fin K ↦ rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ)
    (Finset.mem_univ p)

/-- When `0 < matrixL0Norm G` and `1 ≤ η`, `1 ≤ maxColBlockLength N G Γ η`. -/
theorem one_le_maxColBlockLength {N G : Matrix (Fin K) (Fin K) ℕ} (hG : 0 < matrixL0Norm G)
    (Γ : ℕ) {η : ℕ} (hη : 1 ≤ η) : 1 ≤ maxColBlockLength N G Γ η := by
  rw [matrixL0Norm_def, Finset.card_pos] at hG
  obtain ⟨⟨p, q⟩, hpq⟩ := hG
  rw [Finset.mem_filter] at hpq
  have hrow : 1 ≤ rowL0Norm G p := by
    rw [rowL0Norm_def, Finset.one_le_card]
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq.2⟩⟩
  have hpow : 1 ≤ η ^ Γ := Nat.one_le_pow Γ η hη
  have h1 : 1 ≤ rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ :=
    le_add_right (Nat.mul_pos hrow hpow)
  exact h1.trans (le_maxColBlockLength N G Γ η p)

/-- Upper bound `maxColBlockLength N G Γ η ≤ maxRowLoad N G * (η + 1) ^ Γ`. -/
theorem maxColBlockLength_le_maxRowLoad_mul (N G : Matrix (Fin K) (Fin K) ℕ) (Γ η : ℕ) :
    maxColBlockLength N G Γ η ≤ maxRowLoad N G * (η + 1) ^ Γ := by
  rw [maxColBlockLength_def]
  refine Finset.sup_le fun p _ ↦ ?_
  have hpow : η ^ Γ ≤ (η + 1) ^ Γ := Nat.pow_le_pow_left (Nat.le_succ η) Γ
  calc
    rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ
        ≤ rowL0Norm G p * (η + 1) ^ Γ + gCount N G p * (η + 1) ^ Γ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
    _ = rowLoad N G p * (η + 1) ^ Γ := by rw [rowLoad_def, add_mul]
    _ ≤ maxRowLoad N G * (η + 1) ^ Γ :=
          Nat.mul_le_mul_right _ (rowLoad_le_maxRowLoad N G p)

/-- Finite-$\eta$ lower bound relating `puzzleScore N G` and `maxColBlockLength N G Γ η`:
`puzzleScore N G * (η / (η + 1)) ^ Γ ≤ (matrixL0Norm G * η ^ Γ) / maxColBlockLength N G Γ η`. -/
theorem puzzleScore_mul_pow_le_div_maxColBlockLength {N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : 0 < matrixL0Norm G) (Γ : ℕ) {η : ℕ} (hη : 1 ≤ η) :
    puzzleScore N G * ((η : ℝ) / ((η : ℝ) + 1)) ^ Γ ≤
      ((matrixL0Norm G : ℝ) * (η : ℝ) ^ Γ) / (maxColBlockLength N G Γ η : ℝ) := by
  rw [puzzleScore_def, div_pow, div_mul_div_comm]
  have hmax_pos : (0 : ℝ) < (maxRowLoad N G : ℝ) :=
    Nat.cast_pos.mpr (maxRowLoad_pos_of_matrixL0Norm_pos hG)
  have hcol_pos : (0 : ℝ) < (maxColBlockLength N G Γ η : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxColBlockLength hG Γ hη)
  have hden_le : (maxColBlockLength N G Γ η : ℝ) ≤ (maxRowLoad N G : ℝ) * ((η : ℝ) + 1) ^ Γ := by
    exact_mod_cast maxColBlockLength_le_maxRowLoad_mul N G Γ η
  exact div_le_div_of_nonneg_left (by positivity) hcol_pos hden_le

private lemma tendsto_const_mul_pow_div_pMaxBlockLength
    (N G : Matrix (Fin K) (Fin K) ℕ) (p_max : Fin K) (Γ : ℕ) (c : ℝ) :
    Tendsto (fun η : ℕ ↦ (c * (η : ℝ) ^ Γ) / (pMaxBlockLength N G p_max Γ η : ℝ))
      atTop (nhds (c / (rowLoad N G p_max : ℝ))) := by
  rcases Nat.eq_zero_or_pos (rowLoad N G p_max) with h0 | hpos
  · have hrow0 : rowL0Norm G p_max = 0 := by rw [rowLoad_def] at h0; omega
    have hg0 : gCount N G p_max = 0 := by rw [rowLoad_def] at h0; omega
    simp [pMaxBlockLength_def, h0, hrow0, hg0]
  · have hden_ne : (rowLoad N G p_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hpow : Tendsto (fun η : ℕ ↦ (((η : ℝ) + 1) / (η : ℝ)) ^ Γ) atTop (nhds 1) := by
      have h1 : Tendsto (fun η : ℕ ↦ 1 + (1 : ℝ) / (η : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine (by simpa using h1.pow Γ :
        Tendsto (fun η : ℕ ↦ (1 + (1 : ℝ) / (η : ℝ)) ^ Γ) atTop (nhds 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with η hη
      rw [add_div, div_self (Nat.cast_ne_zero.mpr (by omega) : (η : ℝ) ≠ 0)]
    have hden :
        Tendsto
          (fun η : ℕ ↦
            (rowL0Norm G p_max : ℝ) + (gCount N G p_max : ℝ) * (((η : ℝ) + 1) / (η : ℝ)) ^ Γ)
          atTop (nhds (rowLoad N G p_max : ℝ)) := by
      simpa [rowLoad_def] using
        (tendsto_const_nhds (x := (rowL0Norm G p_max : ℝ))).add
          ((tendsto_const_nhds (x := (gCount N G p_max : ℝ))).mul hpow)
    refine (tendsto_const_nhds.div hden hden_ne).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with η hη
    have hηpow : (η : ℝ) ^ Γ ≠ 0 := pow_ne_zero Γ (Nat.cast_ne_zero.mpr (by omega))
    rw [pMaxBlockLength_def, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hrew :
        ((rowL0Norm G p_max : ℝ) + (gCount N G p_max : ℝ) * (((η : ℝ) + 1) / (η : ℝ)) ^ Γ) *
            (η : ℝ) ^ Γ =
          (rowL0Norm G p_max : ℝ) * (η : ℝ) ^ Γ +
            (gCount N G p_max : ℝ) * ((η : ℝ) + 1) ^ Γ := by
      rw [add_mul, div_pow, mul_assoc, div_mul_cancel₀ _ hηpow]
    rw [← hrew, mul_div_mul_right _ _ hηpow]; rfl

/-- **Asymptotic receiver DoF limit as $\eta \to \infty$**. -/
theorem tendsto_receiverDoF_atTop (N G : Matrix (Fin K) (Fin K) ℕ) (p p_max : Fin K) (Γ : ℕ) :
    Tendsto
      (fun η : ℕ ↦ ((rowL0Norm G p : ℝ) * (η : ℝ) ^ Γ) / (pMaxBlockLength N G p_max Γ η : ℝ))
      atTop (nhds ((rowL0Norm G p : ℝ) / (rowLoad N G p_max : ℝ))) :=
  tendsto_const_mul_pow_div_pMaxBlockLength N G p_max Γ (rowL0Norm G p : ℝ)

/-- **Asymptotic system Sum-DoF limit as $\eta \to \infty$**. -/
theorem tendsto_systemDoF_atTop (N G : Matrix (Fin K) (Fin K) ℕ)
    {p_max : Fin K} (hmax : rowLoad N G p_max = maxRowLoad N G) (Γ : ℕ) :
    Tendsto
      (fun η : ℕ ↦ ((matrixL0Norm G : ℝ) * (η : ℝ) ^ Γ) / (pMaxBlockLength N G p_max Γ η : ℝ))
      atTop (nhds (puzzleScore N G)) := by
  rw [puzzleScore_def, ← hmax]
  exact tendsto_const_mul_pow_div_pMaxBlockLength N G p_max Γ (matrixL0Norm G : ℝ)

/-- **High-SNR pre-log limit of single-stream complex AWGN capacity**. -/
theorem tendsto_complexAWGNCapacityNats_div_log_atTop {c σSq : ℝ} (hc : 0 < c) (hσ : 0 < σSq) :
    Tendsto (fun P : ℝ ↦ InformationTheory.complexAWGNCapacityNats 1 (c * P) σSq / Real.log P)
      atTop (nhds 1) := by
  let a : ℝ := c / σSq
  have ha : 0 < a := div_pos hc hσ
  have hlim (r : ℝ) : Tendsto (fun P : ℝ ↦ Real.log r / Real.log P + 1) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim a) (hlim (1 + a)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 2 (1 / a))] with P hP
    have hP2 : (2 : ℝ) ≤ P := le_of_max_le_left hP
    have haP : 1 ≤ a * P := (div_le_iff₀' ha).mp (le_of_max_le_right hP)
    have hPpos : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    rw [InformationTheory.complexAWGNCapacityNats_def, norm_one, one_pow, mul_one,
      show 1 + c * P / σSq = 1 + a * P by dsimp [a]; ring,
      show Real.log a / Real.log P + 1 = Real.log (a * P) / Real.log P by
        rw [Real.log_mul ha.ne' hPpos.ne', add_div, div_self hlogP.ne']]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos ha hPpos) (by linarith)) hlogP.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP2
    have hPpos : 0 < P := by linarith
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have h1a : 0 < 1 + a := by linarith
    rw [InformationTheory.complexAWGNCapacityNats_def, norm_one, one_pow, mul_one,
      show 1 + c * P / σSq = 1 + a * P by dsimp [a]; ring,
      show Real.log (1 + a) / Real.log P + 1 = Real.log ((1 + a) * P) / Real.log P by
        rw [Real.log_mul h1a.ne' hPpos.ne', add_div, div_self hlogP.ne']]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by nlinarith)) hlogP.le

/-- **High-SNR pre-log limit of single-stream complex Gaussian mutual information**. -/
theorem tendsto_channelMutualInfo_complexGaussian1D_div_log_atTop {c σSq : ℝ}
    (hc : 0 < c) (hσ : 0 < σSq) :
    Tendsto
      (fun P : ℝ ↦
        (InformationTheory.channelMutualInfo
          (InformationTheory.complexGaussian1D 0 (c * P))
          (InformationTheory.complexAWGNKernel 1 σSq)).toReal / Real.log P)
      atTop (nhds 1) := by
  refine (tendsto_complexAWGNCapacityNats_div_log_atTop hc hσ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with P hP
  have hcP : 0 ≤ c * P := mul_nonneg hc.le hP
  rw [InformationTheory.channelMutualInfo_complexGaussian1D_complexAWGNKernel 1 hcP hσ,
    ENNReal.toReal_ofReal (InformationTheory.complexAWGNCapacityNats_nonneg hcP hσ.le)]

end IACodingScheme

/-! ### 2. Uniform Fading Witness Measure on `[-1, 1]` -/

section UniformWitness

/-- Uniform probability measure on `[-1, 1]` used as an auxiliary atomless witness distribution. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.restrict volume (Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `unitUniformMeasure`. -/
lemma unitUniformMeasure_def :
    unitUniformMeasure = (2⁻¹ : ℝ≥0∞) • Measure.restrict volume (Set.Icc (-1 : ℝ) 1) := by rfl

/-- `unitUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitUniformMeasure : IsProbabilityMeasure unitUniformMeasure := by
  refine ⟨?_⟩
  rw [unitUniformMeasure_def, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `unitUniformMeasure` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassUnitUniformMeasure : NullSingletonClass unitUniformMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [unitUniformMeasure_def, smul_apply,
    Measure.restrict_apply (measurableSet_singleton x), smul_eq_mul]
  rw [measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

/-- Almost every sample under `unitUniformMeasure` satisfies `|x| ≤ 1`. -/
theorem ae_abs_le_one_unitUniformMeasure : ∀ᵐ x ∂unitUniformMeasure, |x| ≤ 1 := by
  rw [ae_iff, unitUniformMeasure_def, smul_apply, smul_eq_mul]
  have hmeas : MeasurableSet {x : ℝ | ¬ |x| ≤ 1} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [Measure.restrict_apply hmeas]
  have hempty : {x : ℝ | ¬ |x| ≤ 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by ext x; simp [abs_le]
  rw [hempty, measure_empty, mul_zero]

end UniformWitness

/-! ### 3. Canonical Conflict Embedding & Fading-Seed Pairing -/

section FadingSeedPairing

/-- Canonical injection of `conflictLinks N G g` into `Fin (K * K)`. -/
noncomputable def canonicalConflictEmbedding {K : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ) (g : ℕ) :
    conflictLinks N G g ↪ Fin (K * K) :=
  (Function.Embedding.subtype _).trans <|
    (Fintype.equivFin (Fin K × Fin K)).toEmbedding.trans
      (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv.toEmbedding

/-- Definitional unfolding of `canonicalConflictEmbedding`. -/
lemma canonicalConflictEmbedding_def {K : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ) (g : ℕ) :
    canonicalConflictEmbedding N G g =
      (Function.Embedding.subtype _).trans
        ((Fintype.equivFin (Fin K × Fin K)).toEmbedding.trans
          (Fin.castOrderIso (by simp [Fintype.card_prod])).toEquiv.toEmbedding) := by rfl

/-- Deterministic IA precoding seed space across `T` time slots and `S` precoding symbols. -/
abbrev IASeed (K T S : ℕ) : Type :=
  Fin T → ((Fin S × Fin (K * K)) ⊕ Fin S) → ℂ

/-- Pair a fading realization `H` and an IA seed `ξ` into an `IAVar K (K * K) S` realization. -/
def iaVarOfFadingSeed {K T S : ℕ} (H : Fin T → Fin K → Fin K → ℂ) (ξ : IASeed K T S) :
    Fin T → IAVar K (K * K) S → ℂ :=
  fun t v ↦ match v with
    | .inl (p, q) => H t p q
    | .inr u => ξ t u

/-- Definitional unfolding of `iaVarOfFadingSeed`. -/
lemma iaVarOfFadingSeed_def {K T S : ℕ} (H : Fin T → Fin K → Fin K → ℂ) (ξ : IASeed K T S) :
    iaVarOfFadingSeed H ξ = fun t v ↦ match v with
      | .inl (p, q) => H t p q
      | .inr u => ξ t u := by rfl

private lemma measurePreserving_iaVarOfFadingSeed_slot {K S : ℕ}
    (μ_s μ_f : Measure ℂ) [IsProbabilityMeasure μ_s] [IsProbabilityMeasure μ_f] :
    MeasurePreserving
      (fun p : (((Fin S × Fin (K * K)) ⊕ Fin S) → ℂ) × (Fin K → Fin K → ℂ) ↦
        fun v : IAVar K (K * K) S ↦ match v with | .inl (r, q) => p.2 r q | .inr u => p.1 u)
      ((Measure.pi fun _ : (Fin S × Fin (K * K)) ⊕ Fin S ↦ μ_s).prod
        (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦ μ_f))
      (Measure.pi fun v : IAVar K (K * K) S ↦
        match v with | .inl _ => μ_f | .inr _ => μ_s) := by
  let U := (Fin S × Fin (K * K)) ⊕ Fin S
  let μ_var : IAVar K (K * K) S → Measure ℂ := fun v ↦
    match v with | .inl _ => μ_f | .inr _ => μ_s
  have hprob : ∀ v, IsProbabilityMeasure (μ_var v) := fun v ↦ by
    rcases v with _ | _ <;> dsimp [μ_var] <;> infer_instance
  let φ : (U → ℂ) × (Fin K → Fin K → ℂ) → IAVar K (K * K) S → ℂ := fun p v ↦
    match v with | .inl (r, q) => p.2 r q | .inr u => p.1 u
  have hmeas : Measurable φ := by
    refine measurable_pi_iff.mpr fun v ↦ ?_
    rcases v with ⟨r, q⟩ | u
    · exact (measurable_pi_apply q).comp ((measurable_pi_apply r).comp measurable_snd)
    · exact (measurable_pi_apply u).comp measurable_fst
  refine ⟨hmeas, (Measure.pi_eq (μ := μ_var) fun s hs ↦ ?_).symm⟩
  have hpre : φ ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun u : U ↦ s (.inr u)) ×ˢ
      (Set.univ.pi fun r : Fin K ↦ Set.univ.pi fun q : Fin K ↦ s (.inl (r, q))) := by
    ext ⟨ξ₀, H₀⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, φ]
    constructor
    · intro h
      exact ⟨fun u ↦ h (.inr u), fun r q ↦ h (.inl (r, q))⟩
    · rintro ⟨h1, h2⟩ (⟨r, q⟩ | u)
      · exact h2 r q
      · exact h1 u
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi]
  have h1 : (∏ r : Fin K, (Measure.pi fun _ : Fin K ↦ μ_f) (Set.univ.pi fun q ↦ s (.inl (r, q)))) =
      ∏ pq : Fin K × Fin K, μ_f (s (.inl pq)) := by
    simp only [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun pq : Fin K × Fin K ↦ μ_f (s (.inl pq)))).symm
  rw [h1, mul_comm]
  exact (Fintype.prod_sum_type fun v : IAVar K (K * K) S ↦ μ_var v (s v)).symm

private lemma measurePreserving_iaVarOfFadingSeed {K T S : ℕ}
    (μ_s μ_f : Measure ℂ) [IsProbabilityMeasure μ_s] [IsProbabilityMeasure μ_f] :
    MeasurePreserving
      (fun p : IASeed K T S × (Fin T → Fin K → Fin K → ℂ) ↦ iaVarOfFadingSeed p.2 p.1)
      ((Measure.pi fun _ : Fin T ↦ Measure.pi fun _ ↦ μ_s).prod
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦ μ_f))
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun v : IAVar K (K * K) S ↦
        match v with | .inl _ => μ_f | .inr _ => μ_s) := by
  let U := (Fin S × Fin (K * K)) ⊕ Fin S
  let μA : Measure (U → ℂ) := Measure.pi fun _ ↦ μ_s
  let μB : Measure (Fin K → Fin K → ℂ) := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦ μ_f
  let zip : (Fin T → U → ℂ) × (Fin T → Fin K → Fin K → ℂ) →
      Fin T → (U → ℂ) × (Fin K → Fin K → ℂ) := fun p t ↦ (p.1 t, p.2 t)
  have hzip_meas : Measurable zip :=
    measurable_pi_iff.mpr fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  let fsA : μA.FiniteSpanningSetsIn {s | MeasurableSet s} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ by simp, fun _ ↦ measure_lt_top μA _, Set.iUnion_const _⟩
  let fsB : μB.FiniteSpanningSetsIn {t | MeasurableSet t} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ by simp, fun _ ↦ measure_lt_top μB _, Set.iUnion_const _⟩
  have hzip : MeasurePreserving zip
      ((Measure.pi fun _ ↦ μA).prod (Measure.pi fun _ ↦ μB))
      (Measure.pi fun _ ↦ μA.prod μB) := by
    refine ⟨hzip_meas, (Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod)
      (fun _ ↦ isPiSystem_prod) (fun _ ↦ fsA.prod fsB) fun s hs ↦ ?_).symm⟩
    choose u hu v hv huv using hs
    have hpre : zip ⁻¹' Set.univ.pi s = (Set.univ.pi u) ×ˢ (Set.univ.pi v) := by
      ext ⟨f, g⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, zip, ← huv]
      exact forall_and
    rw [Measure.map_apply hzip_meas (MeasurableSet.univ_pi fun t ↦ huv t ▸ (hu t).prod (hv t)),
      hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [← huv t, Measure.prod_prod]
  let μ_var : IAVar K (K * K) S → Measure ℂ := fun v ↦
    match v with | .inl _ => μ_f | .inr _ => μ_s
  have : ∀ v, IsProbabilityMeasure (μ_var v) := fun v ↦ by
    rcases v with _ | _ <;> dsimp [μ_var] <;> infer_instance
  exact (measurePreserving_pi (fun _ : Fin T ↦ μA.prod μB) (fun _ : Fin T ↦ Measure.pi μ_var)
    fun _ : Fin T ↦ measurePreserving_iaVarOfFadingSeed_slot (K := K) (S := S) μ_s μ_f).comp hzip

/-- Existence of a uniformly bounded deterministic IA precoding seed `ξ` under which
$\boldsymbol{\Lambda}_p$ has full column rank for every receiver $p$ almost surely. -/
theorem exists_bounded_iaSeed_fullRank_ae {K T η : ℕ} {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G)
    (hT : ∀ p : Fin K, rowL0Norm G p * η ^ (K * K) + gCount N G p * (η + 1) ^ (K * K) ≤ T)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re] :
    ∃ ξ : IASeed K T (maxSymbol G),
      (∀ t u, ‖ξ t u‖ ^ 2 ≤ 2) ∧
      ∀ᵐ H ∂(blockFadingMeasure K T μ_re),
        ∀ p : Fin K,
          Function.Injective
            (lambdaMatrix N G (canonicalConflictEmbedding N G)
              (iaVarOfFadingSeed H ξ) p (η := η)).mulVec := by
  let S := maxSymbol G
  let U := (Fin S × Fin (K * K)) ⊕ Fin S
  let μ_f := complexFadingMeasure μ_re
  let μ_s := complexFadingMeasure unitUniformMeasure
  let μ_var : Fin T → IAVar K (K * K) S → Measure ℂ := fun _ v ↦ match v with
    | .inl _ => μ_f
    | .inr _ => μ_s
  have hprob : ∀ t v, IsProbabilityMeasure (μ_var t v) := fun t v ↦ by
    cases v <;> dsimp [μ_var] <;> infer_instance
  have hnull : ∀ t v, NullSingletonClass (μ_var t v) := fun t v ↦ by
    cases v <;> dsimp [μ_var] <;> infer_instance
  let P_var : Measure (Fin T → IAVar K (K * K) S → ℂ) :=
    Measure.pi fun t : Fin T ↦ Measure.pi (μ_var t)
  have hinj_ae : ∀ᵐ X ∂P_var, ∀ p : Fin K,
      Function.Injective
        (lambdaMatrix N G (canonicalConflictEmbedding N G) X p (η := η)).mulVec :=
    eventually_all.mpr fun p ↦
      @lambdaMatrix_mulVec_injective_ae K M N G hG T (K * K) η
        (canonicalConflictEmbedding N G) p (hT p) μ_var hprob hnull
  let seedMeasure : Measure (IASeed K T S) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : U ↦ μ_s
  have hseed_bd : ∀ᵐ ξ ∂seedMeasure, ∀ t u, ‖ξ t u‖ ^ 2 ≤ 2 := by
    have hz : ∀ᵐ z ∂μ_s, ‖z‖ ^ 2 ≤ 2 := by
      simpa using ae_norm_sq_le_complexFadingMeasure ae_abs_le_one_unitUniformMeasure
    rw [eventually_all]; intro t
    rw [eventually_all]; intro u
    have h1 := (measurePreserving_eval (fun _ : Fin T ↦ Measure.pi fun _ : U ↦ μ_s)
      t).quasiMeasurePreserving
    have h2 := (measurePreserving_eval (fun _ : U ↦ μ_s) u).quasiMeasurePreserving
    exact (h2.comp h1).ae hz
  have hmp := measurePreserving_iaVarOfFadingSeed (K := K) (T := T) (S := S) μ_s μ_f
  have hprod_ae : ∀ᵐ p ∂(seedMeasure.prod (blockFadingMeasure K T μ_re)),
      ∀ q : Fin K,
        Function.Injective
          (lambdaMatrix N G (canonicalConflictEmbedding N G)
            (iaVarOfFadingSeed p.2 p.1) q (η := η)).mulVec := by
    dsimp [seedMeasure]
    rw [blockFadingMeasure_def]
    exact hmp.quasiMeasurePreserving.ae hinj_ae
  exact (hseed_bd.and (Measure.ae_ae_of_ae_prod hprod_ae)).exists

end FadingSeedPairing

/-! ### 4. Measurable Moore-Penrose Zero-Forcing Filter -/

section MoorePenroseZF

/-- For any tall matrix `A` with injective `mulVec` over `ℂ`, `Aᴴ * A` has non-zero determinant. -/
theorem det_conjTranspose_mul_self_ne_zero_of_mulVec_injective {T : ℕ} {J : Type*}
    [Fintype J] [DecidableEq J] {A : Matrix (Fin T) J ℂ}
    (hinj : Function.Injective A.mulVec) : (Aᴴ * A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct (star v) ((Aᴴ * A).mulVec v) = 0 := by rw [hv0, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose] at hdot
  have hsum : ∑ t : Fin T, Complex.normSq (A.mulVec v t) = 0 := by
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, star_star, Complex.zero_re] at hre
    rw [Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.sq_norm]
  have hav : A.mulVec v = 0 := by
    ext t
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp
      hsum t (Finset.mem_univ t)
    exact Complex.normSq_eq_zero.mp ht
  exact hv_ne (hinj (hav.trans A.mulVec_zero.symm))

/-- Explicit Moore–Penrose pseudoinverse zero-forcing filter row for signal index `s` at
receiver `p`. -/
noncomputable def moorePenroseZFFilter {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (H : Fin T → Fin K → Fin K → ℂ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) : Fin T → ℂ :=
  let A := lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η)
  fun t ↦ ((Aᴴ * A)⁻¹ * Aᴴ) (.inl s) t

/-- Definitional unfolding of `moorePenroseZFFilter`. -/
lemma moorePenroseZFFilter_def {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (H : Fin T → Fin K → Fin K → ℂ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) :
    moorePenroseZFFilter N G ξ H p s =
      let A :=
        lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η)
      fun t ↦ ((Aᴴ * A)⁻¹ * Aᴴ) (.inl s) t := by rfl

private lemma measurable_lambdaMatrix_entry {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (p : Fin K) (t : Fin T)
    (c : LambdaColIndex N G p (K * K) η) :
    Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦
      lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p t c) := by
  simp_rw [lambdaMatrix_apply_eq_prod]
  refine Finset.measurable_prod _ fun v _ ↦ Measurable.pow_const ?_ _
  cases v with
  | inl pq =>
      exact (measurable_pi_apply pq.2).comp
        ((measurable_pi_apply pq.1).comp (measurable_pi_apply t))
  | inr u => exact measurable_const

private lemma measurable_gram_entry {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (p : Fin K)
    (a b : LambdaColIndex N G p (K * K) η) :
    Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦
      ((lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η))ᴴ *
        lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
          (η := η)) a b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum _ fun r _ ↦
    (continuous_star.measurable.comp (measurable_lambdaMatrix_entry N G ξ p r a)).mul
      (measurable_lambdaMatrix_entry N G ξ p r b)

private lemma measurable_gram_det {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (p : Fin K) :
    Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦
      ((lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η))ᴴ *
        lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
          (η := η)).det) := by
  classical
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul
    (Finset.measurable_prod _ fun i _ ↦ measurable_gram_entry N G ξ p (σ i) i) _

/-- The Moore–Penrose zero-forcing filter `moorePenroseZFFilter` depends measurably on `H`. -/
theorem measurable_moorePenroseZFFilter {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (p : Fin K) (s : SignalColIndex G p (K * K) η) :
    Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦ moorePenroseZFFilter N G ξ H p s) := by
  classical
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp only [moorePenroseZFFilter_def, Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
  · have hadj : Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦
        ((lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η))ᴴ *
          lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
            (η := η)).adjugate (.inl s) j) := by
      simp only [Matrix.adjugate_apply, Matrix.det_apply, Matrix.updateRow_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul
        (Finset.measurable_prod _ fun i _ ↦ ?_) _
      split_ifs
      · exact measurable_const
      · exact measurable_gram_entry N G ξ p (σ i) i
    exact (measurable_gram_det N G ξ p).inv.mul hadj
  · exact continuous_star.measurable.comp (measurable_lambdaMatrix_entry N G ξ p t j)

/-- Exact linear signal decoupling and interference cancellation of `moorePenroseZFFilter`
whenever `Aᴴ * A` is nonsingular. -/
theorem moorePenroseZFFilter_decouple {K T η : ℕ} {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G)
    {ξ : IASeed K T (maxSymbol G)} {H : Fin T → Fin K → Fin K → ℂ} {p : Fin K}
    (hdet : ((lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
        (η := η))ᴴ *
      lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
        (η := η)).det ≠ 0)
    (s : SignalColIndex G p (K * K) η)
    (b : Fin K → Fin K → (Fin (K * K) → Fin η) → ℂ)
    (Z : Fin K → Fin T → ℂ) :
    dotProduct (moorePenroseZFFilter N G ξ H p s)
      (channelOutput N (fun r q t ↦ H t r q)
        (iaTransmitVec N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) b) Z p) =
      b p s.1.1 s.2 + dotProduct (moorePenroseZFFilter N G ξ H p s) (Z p) := by
  let ι := canonicalConflictEmbedding N G
  let X_var := iaVarOfFadingSeed H ξ
  let A := lambdaMatrix N G ι X_var p (η := η)
  let w : LambdaColIndex N G p (K * K) η → ℂ :=
    Sum.elim (fun qα ↦ b p qα.1.1 qα.2) (iaInterferenceCoeff N G ι b p)
  have hout :
      channelOutput N (fun r q t ↦ H t r q) (iaTransmitVec N G ι X_var b) Z p =
        A.mulVec w + Z p := by
    change channelOutput N (fun r q t ↦ X_var t (.inl (r, q)))
      (iaTransmitVec N G ι X_var b) Z p = A.mulVec w + Z p
    rw [iaChannelOutput_eq_desired_add_interference_add_noise hN hMN hG,
      iaDesiredAddInterference_eq_lambdaMatrix_mulVec]
  rw [hout, dotProduct_add]
  congr 1
  have hinv : (Aᴴ * A)⁻¹ * (Aᴴ * A) = 1 :=
    Matrix.nonsing_inv_mul (Aᴴ * A) (isUnit_iff_ne_zero.mpr hdet)
  have hdot_eq : dotProduct (moorePenroseZFFilter N G ξ H p s) (A.mulVec w) =
      (((Aᴴ * A)⁻¹ * Aᴴ) *ᵥ (A *ᵥ w)) (.inl s) := rfl
  rw [hdot_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc ((Aᴴ * A)⁻¹) Aᴴ A, hinv, Matrix.one_mulVec]
  rfl

end MoorePenroseZF

/-! ### 5. Good Fading Set, Uniform Precoding Power Bound, and Post-ZF Noise Second Moment -/

section GoodFadingAndNoise

/-- Truncation set of fading realizations `H` with bounded entry norms, full-rank
$\boldsymbol{\Lambda}_p$, and Moore–Penrose zero-forcing filter norm squared bounded by `R_zf`. -/
def goodFadingSet {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ) (ξ : IASeed K T (maxSymbol G))
    (H_max R_zf : ℝ) : Set (Fin T → Fin K → Fin K → ℂ) :=
  {H | (∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2) ∧
    (∀ p : Fin K,
      let A := lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η)
      (Aᴴ * A).det ≠ 0) ∧
    (∀ (p : Fin K) (s : SignalColIndex G p (K * K) η),
      ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s t‖ ^ 2 ≤ R_zf)}

/-- Definitional unfolding of `goodFadingSet`. -/
lemma goodFadingSet_def {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (H_max R_zf : ℝ) :
    goodFadingSet N G ξ H_max R_zf (η := η) =
      {H | (∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2) ∧
        (∀ p : Fin K,
          let A :=
            lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η)
          (Aᴴ * A).det ≠ 0) ∧
        (∀ (p : Fin K) (s : SignalColIndex G p (K * K) η),
          ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s t‖ ^ 2 ≤ R_zf)} := by rfl

/-- `goodFadingSet` is Borel measurable. -/
theorem measurableSet_goodFadingSet {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (H_max R_zf : ℝ) :
    MeasurableSet (goodFadingSet N G ξ H_max R_zf (η := η)) := by
  have h1 : MeasurableSet
      {H : Fin T → Fin K → Fin K → ℂ | ∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2} := by
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun p ↦
      MeasurableSet.iInter fun q ↦ ?_
    exact measurableSet_le ((continuous_norm.pow 2).measurable.comp
      ((measurable_pi_apply q).comp ((measurable_pi_apply p).comp (measurable_pi_apply t))))
      measurable_const
  have h2 : MeasurableSet {H : Fin T → Fin K → Fin K → ℂ | ∀ p : Fin K,
      ((lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p (η := η))ᴴ *
        lambdaMatrix N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ) p
          (η := η)).det ≠ 0} := by
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p ↦
      (measurable_gram_det N G ξ p (measurableSet_singleton 0)).compl
  have h3 : MeasurableSet {H : Fin T → Fin K → Fin K → ℂ |
      ∀ (p : Fin K) (s : SignalColIndex G p (K * K) η),
        ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s t‖ ^ 2 ≤ R_zf} := by
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun s ↦ ?_
    exact measurableSet_le (Finset.measurable_sum _ fun t _ ↦
      (continuous_norm.pow 2).measurable.comp
        ((measurable_pi_apply t).comp (measurable_moorePenroseZFFilter N G ξ p s)))
      measurable_const
  rw [goodFadingSet_def]
  exact h1.inter (h2.inter h3)

/-- For any `δ > 0`, `goodFadingSet` captures probability at least `1 - δ` for sufficiently large
`R_zf ≥ 1`. -/
theorem exists_goodFadingSet_measure_ge {K T η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re]
    {H_max : ℝ} (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max)
    (ξ : IASeed K T (maxSymbol G))
    (hξ : ∀ᵐ H ∂(blockFadingMeasure K T μ_re),
      ∀ p : Fin K,
        Function.Injective
          (lambdaMatrix N G (canonicalConflictEmbedding N G)
            (iaVarOfFadingSeed H ξ) p (η := η)).mulVec)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R_zf : ℝ,
      1 ≤ R_zf ∧
        1 - δ ≤ (blockFadingMeasure K T μ_re).real (goodFadingSet N G ξ H_max R_zf (η := η)) := by
  let P := blockFadingMeasure K T μ_re
  let f : (Fin T → Fin K → Fin K → ℂ) → ℝ := fun H ↦
    ∑ p : Fin K, ∑ s : SignalColIndex G p (K * K) η,
      ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s t‖ ^ 2
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun s _ ↦
      Finset.measurable_sum _ fun t _ ↦ (continuous_norm.pow 2).measurable.comp
        ((measurable_pi_apply t).comp (measurable_moorePenroseZFFilter N G ξ p s))
  let U : ℕ → Set (Fin T → Fin K → Fin K → ℂ) := fun n ↦ {H | f H ≤ (n + 1 : ℝ)}
  have hU_mono : Monotone U := fun m n hmn H hHm ↦ by
    dsimp [U] at hHm ⊢
    exact hHm.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hU_univ : (⋃ n : ℕ, U n) = Set.univ := by
    ext H
    simp only [Set.mem_iUnion, Set.mem_ofPred, U, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (f H)
    exact ⟨n, hn.trans (by linarith)⟩
  have hlim_enn : Tendsto (fun n : ℕ ↦ P (U n)) atTop (nhds 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hU_mono
    rwa [hU_univ, measure_univ] at h
  have hlim_real : Tendsto (fun n : ℕ ↦ P.real (U n)) atTop (nhds 1) :=
    (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).tendsto.comp hlim_enn
  obtain ⟨n, hn⟩ := (hlim_real.eventually (Ici_mem_nhds (by linarith : 1 - δ < 1))).exists
  refine ⟨(n + 1 : ℝ), by linarith, hn.trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae ?_))⟩
  filter_upwards [ae_norm_sq_le_blockFadingMeasure K T hsupp, hξ] with H hbd hinj hHn
  refine ⟨hbd, fun p ↦ det_conjTranspose_mul_self_ne_zero_of_mulVec_injective (hinj p),
    fun p s ↦ ?_⟩
  have hs_le : (∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s t‖ ^ 2) ≤
      ∑ s' : SignalColIndex G p (K * K) η,
        ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s' t‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun s' : SignalColIndex G p (K * K) η ↦
        ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s' t‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  have hp_le : (∑ s' : SignalColIndex G p (K * K) η,
      ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p s' t‖ ^ 2) ≤ f H :=
    Finset.single_le_sum
      (f := fun p' : Fin K ↦ ∑ s' : SignalColIndex G p' (K * K) η,
        ∑ t : Fin T, ‖moorePenroseZFFilter N G ξ H p' s' t‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ p)
  exact hs_le.trans (hp_le.trans hHn)

/-- Uniform upper bound on the squared Frobenius norm of the precoding matrices `matrixU` over
all bounded channel realizations. -/
theorem exists_precoding_norm_sq_bound {K T : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T (maxSymbol G)) (hξ : ∀ t u, ‖ξ t u‖ ^ 2 ≤ 2)
    (H_max : ℝ) (η : ℕ) :
    ∃ B_U : ℝ,
      0 < B_U ∧
        ∀ H : Fin T → Fin K → Fin K → ℂ,
          (∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2) →
          ∀ (q : Fin K) (t : Fin T),
            (∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q),
              ∑ α : Fin (K * K) → Fin η,
                ‖matrixU N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ)
                  ⟨G p q, entry_lt_maxSymbol G p q⟩ t α‖ ^ 2) ≤ B_U := by
  let ι := canonicalConflictEmbedding N G
  let M₀ : ℝ := max 2 (2 * H_max ^ 2)
  have hM₀_nonneg : 0 ≤ M₀ := le_trans zero_le_two (le_max_left _ _)
  let colBound : Fin (maxSymbol G) → (Fin (K * K) → Fin η) → ℝ := fun g α ↦
    ∏ v : IAVar K (K * K) (maxSymbol G), M₀ ^ (uColumnExponent N G ι g α v)
  let qBound : Fin K → ℝ := fun q ↦
    ∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q),
      ∑ α : Fin (K * K) → Fin η, colBound ⟨G p q, entry_lt_maxSymbol G p q⟩ α
  have hqBound_nonneg : ∀ q, 0 ≤ qBound q := fun q ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg hM₀_nonneg _
  refine ⟨1 + ∑ q : Fin K, qBound q,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun q _ ↦ hqBound_nonneg q),
    fun H hH_bd q t ↦ ?_⟩
  have hvar_bd : ∀ v : IAVar K (K * K) (maxSymbol G),
      ‖iaVarOfFadingSeed H ξ t v‖ ^ 2 ≤ M₀ := by
    rintro (⟨p, q'⟩ | u)
    · exact (hH_bd t p q').trans (le_max_right _ _)
    · exact (hξ t u).trans (le_max_left _ _)
  have hU_bd : ∀ (g : Fin (maxSymbol G)) (α : Fin (K * K) → Fin η),
      ‖matrixU N G ι (iaVarOfFadingSeed H ξ) g t α‖ ^ 2 ≤ colBound g α := by
    intro g α
    rw [matrixU_apply, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun v _ ↦ ?_
    rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hvar_bd v) _
  have hsum_le :
      (∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q),
        ∑ α : Fin (K * K) → Fin η,
          ‖matrixU N G ι (iaVarOfFadingSeed H ξ) ⟨G p q, entry_lt_maxSymbol G p q⟩ t α‖ ^ 2) ≤
        qBound q :=
    Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun α _ ↦
      hU_bd ⟨G p q, entry_lt_maxSymbol G p q⟩ α
  exact hsum_le.trans ((Finset.single_le_sum (fun q' _ ↦ hqBound_nonneg q')
    (Finset.mem_univ q)).trans (by linarith))

private lemma integrable_and_integral_norm_sq_dotProduct_pi :
    ∀ {T : ℕ} (w : Fin T → ℂ),
      Integrable (fun z : Fin T → ℂ ↦ ‖dotProduct w z‖ ^ 2)
        (Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 1) ∧
      ∫ z : Fin T → ℂ, ‖dotProduct w z‖ ^ 2
          ∂(Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 1) =
        ∑ t : Fin T, ‖w t‖ ^ 2
  | 0, w => by
      have h0 : (fun z : Fin 0 → ℂ ↦ ‖dotProduct w z‖ ^ 2) = 0 := by ext z; simp [dotProduct]
      have hs0 : (∑ t : Fin 0, ‖w t‖ ^ 2) = 0 := by simp
      rw [h0, hs0]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  | T + 1, w => by
      let γ := InformationTheory.complexGaussian1D 0 1
      let νT : Measure (Fin T → ℂ) := Measure.pi fun _ : Fin T ↦ γ
      let νS : Measure (Fin (T + 1) → ℂ) := Measure.pi fun _ : Fin (T + 1) ↦ γ
      let w' : Fin T → ℂ := fun t ↦ w t.succ
      obtain ⟨hIH_int, hIH_val⟩ := integrable_and_integral_norm_sq_dotProduct_pi w'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ ℂ) 0
      have hmp : MeasurePreserving e νS (γ.prod νT) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ γ) 0
      let f : ℂ × (Fin T → ℂ) → ℝ := fun x ↦
        ‖w 0‖ ^ 2 * ‖x.1‖ ^ 2 + 2 * (w 0 * x.1 * star (dotProduct w' x.2)).re +
          ‖dotProduct w' x.2‖ ^ 2
      have hf_eq : ∀ z : Fin (T + 1) → ℂ, ‖dotProduct w z‖ ^ 2 = f (e z) := by
        intro z
        have he1 : (e z).1 = z 0 := rfl
        have he2 : (e z).2 = fun t : Fin T ↦ z t.succ := rfl
        dsimp only [f]; rw [he1, he2]
        have hdot : dotProduct w z = w 0 * z 0 + dotProduct w' (fun t : Fin T ↦ z t.succ) := by
          simp [dotProduct, Fin.sum_univ_succ, w']
        rw [hdot, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.sq_norm,
          Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have h1_int : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) γ :=
        InformationTheory.integrable_norm_sq_complexGaussian1D 0 1
      have hz_int : Integrable (fun z : ℂ ↦ z) γ :=
        (InformationTheory.memLp_id_complexGaussian1D 0 1 1 (by norm_num)).integrable le_rfl
      have hy_int : Integrable (fun y : Fin T → ℂ ↦ dotProduct w' y) νT := by
        have hcont : Continuous (fun y : Fin T → ℂ ↦ dotProduct w' y) := by
          simp only [dotProduct]; fun_prop
        refine ((integrable_const 1).add hIH_int).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        dsimp; nlinarith [sq_nonneg (‖dotProduct w' y‖ - 1), norm_nonneg (dotProduct w' y)]
      have hmul_int : Integrable
          (fun x : ℂ × (Fin T → ℂ) ↦ w 0 * (x.1 * star (dotProduct w' x.2))) (γ.prod νT) :=
        (hz_int.mul_prod ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hy_int)).const_mul (w 0)
      have hterm1_int : Integrable (fun x : ℂ × (Fin T → ℂ) ↦ ‖w 0‖ ^ 2 * ‖x.1‖ ^ 2)
          (γ.prod νT) :=
        ((MeasureTheory.measurePreserving_fst (μ := γ) (ν := νT)).integrable_comp
          h1_int.aestronglyMeasurable).mpr h1_int |>.const_mul _
      have hterm2_int : Integrable
          (fun x : ℂ × (Fin T → ℂ) ↦ 2 * (w 0 * x.1 * star (dotProduct w' x.2)).re)
          (γ.prod νT) := by
        simpa [mul_assoc] using (Complex.reCLM.integrable_comp hmul_int).const_mul 2
      have hterm3_int : Integrable (fun x : ℂ × (Fin T → ℂ) ↦ ‖dotProduct w' x.2‖ ^ 2)
          (γ.prod νT) :=
        ((MeasureTheory.measurePreserving_snd (μ := γ) (ν := νT)).integrable_comp
          hIH_int.aestronglyMeasurable).mpr hIH_int
      have hf_int : Integrable f (γ.prod νT) := (hterm1_int.add hterm2_int).add hterm3_int
      refine ⟨?_, ?_⟩
      · rw [show (fun z : Fin (T + 1) → ℂ ↦ ‖dotProduct w z‖ ^ 2) = f ∘ e from funext hf_eq]
        exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf_int
      · simp_rw [hf_eq]
        change ∫ x : Fin (T + 1) → ℂ, f (e x) ∂νS = _
        rw [hmp.integral_comp' f]
        dsimp only [f]
        have h12_int : Integrable
            (fun x : ℂ × (Fin T → ℂ) ↦
              ‖w 0‖ ^ 2 * ‖x.1‖ ^ 2 + 2 * (w 0 * x.1 * star (dotProduct w' x.2)).re)
            (γ.prod νT) := hterm1_int.add hterm2_int
        rw [integral_add h12_int hterm3_int, integral_add hterm1_int hterm2_int]
        have hνT_prob : IsProbabilityMeasure νT := by dsimp [νT]; infer_instance
        have hνT_univ : νT.real Set.univ = 1 := by simp [Measure.real]
        have hγ_univ : γ.real Set.univ = 1 := by simp [Measure.real]
        have hi1 : ∫ x : ℂ × (Fin T → ℂ), ‖w 0‖ ^ 2 * ‖x.1‖ ^ 2 ∂(γ.prod νT) = ‖w 0‖ ^ 2 := by
          rw [integral_prod _ hterm1_int]
          simp only [integral_const, hνT_univ, one_smul, integral_const_mul]
          rw [InformationTheory.integral_norm_sq_complexGaussian1D zero_le_one, mul_one]
        have hi2 : ∫ x : ℂ × (Fin T → ℂ),
            2 * (w 0 * x.1 * star (dotProduct w' x.2)).re ∂(γ.prod νT) = 0 := by
          rw [integral_const_mul]
          have hre_eq : (∫ x : ℂ × (Fin T → ℂ), (w 0 * x.1 * star (dotProduct w' x.2)).re
              ∂(γ.prod νT)) = (∫ x : ℂ × (Fin T → ℂ),
                w 0 * (x.1 * star (dotProduct w' x.2)) ∂(γ.prod νT)).re := by
            have h := Complex.reCLM.integral_comp_comm hmul_int
            rwa [show (fun x : ℂ × (Fin T → ℂ) ↦
                Complex.reCLM (w 0 * (x.1 * star (dotProduct w' x.2)))) =
                (fun x : ℂ × (Fin T → ℂ) ↦ (w 0 * x.1 * star (dotProduct w' x.2)).re) by
              ext x; simp [mul_assoc]] at h
          rw [hre_eq, integral_const_mul, integral_prod_mul (fun x : ℂ ↦ x)
            (fun y : Fin T → ℂ ↦ star (dotProduct w' y)),
            InformationTheory.integral_id_complexGaussian1D 0 1, zero_mul, mul_zero,
            Complex.zero_re, mul_zero]
        have hi3 : ∫ x : ℂ × (Fin T → ℂ), ‖dotProduct w' x.2‖ ^ 2 ∂(γ.prod νT) =
            ∑ t : Fin T, ‖w' t‖ ^ 2 := by
          rw [integral_prod_symm _ hterm3_int]
          simp only [integral_const, hγ_univ, one_smul]
          exact hIH_val
        rw [hi1, hi2, hi3, add_zero, Fin.sum_univ_succ]

private lemma measurePreserving_blockNoise_proj {K T : ℕ} (p : Fin K) :
    MeasurePreserving (fun Z : Fin T → Fin K → ℂ ↦ fun t ↦ Z t p)
      (blockNoiseMeasure K T)
      (Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 1) := by
  rw [blockNoiseMeasure_def]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    MeasureTheory.measurePreserving_eval
      (fun _ : Fin K ↦ InformationTheory.complexGaussian1D 0 1) p

/-- Integrability of the post-ZF Gaussian noise squared norm under `blockNoiseMeasure K T`. -/
theorem integrable_norm_sq_dotProduct_blockNoise {K T : ℕ} (p : Fin K) (w : Fin T → ℂ) :
    Integrable (fun Z : Fin T → Fin K → ℂ ↦ ‖dotProduct w (fun t ↦ Z t p)‖ ^ 2)
      (blockNoiseMeasure K T) := by
  obtain ⟨hint, _⟩ := integrable_and_integral_norm_sq_dotProduct_pi w
  exact ((measurePreserving_blockNoise_proj p).integrable_comp hint.aestronglyMeasurable).mpr hint

/-- **Post-ZF noise second moment**:
$\mathbb{E}[\|\langle w, Z_p \rangle\|^2] =
  \sum_{t=1}^T \|w_t\|^2$ under `blockNoiseMeasure K T`. -/
theorem integral_norm_sq_dotProduct_blockNoise {K T : ℕ} (p : Fin K) (w : Fin T → ℂ) :
    ∫ Z : Fin T → Fin K → ℂ, ‖dotProduct w (fun t ↦ Z t p)‖ ^ 2 ∂(blockNoiseMeasure K T) =
      ∑ t : Fin T, ‖w t‖ ^ 2 := by
  obtain ⟨hint, hval⟩ := integrable_and_integral_norm_sq_dotProduct_pi w
  have hmp := measurePreserving_blockNoise_proj (K := K) (T := T) p
  have hint' : AEStronglyMeasurable (fun z : Fin T → ℂ ↦ ‖dotProduct w z‖ ^ 2)
      (Measure.map (fun Z : Fin T → Fin K → ℂ ↦ fun t ↦ Z t p) (blockNoiseMeasure K T)) := by
    rw [hmp.map_eq]
    exact hint.aestronglyMeasurable
  rw [← hval, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hint']

end GoodFadingAndNoise

end Papers.arxiv_2402_02189
