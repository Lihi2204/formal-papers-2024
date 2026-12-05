module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Erez, Or Ordentlich, Shlomo Shamai,
   "Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels,
   and for Information Combining", arXiv:2401.14710 (v1), https://arxiv.org/abs/2401.14710.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14710.Applications
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Combining, Input-Dependent SDPI Bounds, and Universal BSC Bounds
Formalizes Section III (*Information Combining*), Theorem 2, Remark 3 (*Information Bottleneck and
$\alpha \le 1$*), Remark 4 (*$P_X = \mathrm{Bern}(1/2)$ and $W = \mathrm{BSC}$*), and channel order
tensorization from Erez, Ordentlich, and Shamai (`arXiv:2401.14710v1`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti

namespace Papers.arxiv_2401_14710

/-! ### Section 1: Posterior Channel, Memoryless Decomposition, and Repetition Transmission -/

private lemma map_equiv {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) : q.map e b = q (e.symm b) :=
  by rw [PMF.map_apply, tsum_eq_single (e.symm b)] <;>
       [simp; (intro a ha; simp [show b ≠ e a from fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])])]

/-- Joint-entropy formula for base-$2$ channel mutual information. -/
theorem channelMutualInfo_eq_joint {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (W :
    DiscreteChannel X Y) : channelMutualInfo p W = (pmfShannonEntropyReal p + pmfShannonEntropyReal
    (channelOutputPMF p W) - pmfShannonEntropyReal (channelJointPMF p W)) / Real.log 2 := by
  rw [channelMutualInfo_def, pmfShannonEntropyReal_channelJointPMF]; congr 1; ring

/-- Pushforward of `pU` along `f : U → X` before `W` equals mutual information of `W ∘ f`. -/
theorem channelMutualInfo_map {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U) (f :
    U → X) (W : DiscreteChannel X Y) : channelMutualInfo (pU.map f) W = channelMutualInfo pU (fun u
    ↦ W (f u)) := by
  classical
  have hmap : ∀ x : X, ((pU.map f) x).toReal = ∑ u : U, if x = f u then (pU u).toReal else 0 :=
    fun x ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ ↦ by
        split_ifs <;> simp [pU.apply_ne_top u])]
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> [rfl; exact ENNReal.toReal_zero]
  have hcond : ∑ x : X, ((pU.map f) x).toReal * pmfShannonEntropyReal (W x) =
      ∑ u : U, (pU u).toReal * pmfShannonEntropyReal (W (f u)) := by
    simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (f u)] <;>
      [simp; (intro x _ hx; simp [hx]); (intro h; exact (h (mem_univ _)).elim)]
  rw [channelMutualInfo_def, channelMutualInfo_def, show channelOutputPMF (pU.map f) W =
    channelOutputPMF pU (fun u ↦ W (f u)) from PMF.bind_map pU f W, hcond]

/-- Post-composing a discrete channel with an injective output map preserves `channelMutualInfo`. -/
theorem channelMutualInfo_map_right_of_injective {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype
    Y'] (pX : PMF X) (W : DiscreteChannel X Y) {f : Y → Y'} (hf : Function.Injective f) :
    channelMutualInfo pX (fun x ↦ (W x).map f) = channelMutualInfo pX W := by
  have hout : channelOutputPMF pX (fun x ↦ (W x).map f) = (channelOutputPMF pX W).map f :=
    (PMF.map_bind pX W f).symm; rw [channelMutualInfo_def, channelMutualInfo_def, hout,
    pmfShannonEntropyReal_map_of_injective _ hf]; simp_rw [pmfShannonEntropyReal_map_of_injective _
    hf]

/-- Bayes posterior channel $P_{X \mid Z} : Z \to \mathrm{PMF}\,X$ for prior $p_X$ and $V$. -/
def posteriorChannel {X Z : Type*} [Fintype X] (pX : PMF X) (V : DiscreteChannel X Z) :
    DiscreteChannel Z X := fun z ↦ if hz : channelOutputPMF pX V z ≠ 0 then PMF.ofFintype (fun x ↦
    pX x * V x z * (channelOutputPMF pX V z)⁻¹) (by rw [← Finset.sum_mul, ←
    channelOutputPMF_apply_fintype, ENNReal.mul_inv_cancel hz ((channelOutputPMF pX V).apply_ne_top
    z)]) else pX

/-- Bayes joint-law identity: $P_Z(z) P_{X \mid Z}(x \mid z) = P_X(x) V(z \mid x)$. -/
theorem channelOutputPMF_mul_posteriorChannel_apply {X Z : Type*} [Fintype X] (pX : PMF X) (V :
    DiscreteChannel X Z) (z : Z) (x : X) : channelOutputPMF pX V z * posteriorChannel pX V z x = pX
    x * V x z := by
  unfold posteriorChannel; split_ifs with hz
  · rw [PMF.ofFintype_apply, mul_comm (channelOutputPMF pX V z), mul_assoc, ENNReal.inv_mul_cancel
      hz ((channelOutputPMF pX V).apply_ne_top z), mul_one]
  · push Not at hz; rw [hz, zero_mul]; have hsum : ∑ x' : X, pX x' * V x' z = 0 :=
      (by rwa [← channelOutputPMF_apply_fintype]); exact (le_antisymm ((Finset.single_le_sum (f :=
      fun x' : X ↦ pX x' * V x' z) (fun _ _ ↦ zero_le) (Finset.mem_univ x)).trans_eq hsum)
      zero_le).symm

/-- Passing the output distribution $P_Z = p_X V$ through `posteriorChannel pX V` recovers $p_X$. -/
@[simp] theorem channelOutputPMF_posteriorChannel {X Z : Type*} [Fintype X] [Finite Z] (pX : PMF X)
    (V : DiscreteChannel X Z) : channelOutputPMF (channelOutputPMF pX V) (posteriorChannel pX V) =
    pX := by
  cases nonempty_fintype Z; ext x; have hsum : ∑ z : Z, V x z = 1 :=
    (by rw [← (V x).tsum_coe, tsum_fintype]); rw [channelOutputPMF_apply_fintype, Finset.sum_congr
    rfl fun z _ ↦ channelOutputPMF_mul_posteriorChannel_apply pX V z x, ← Finset.mul_sum, hsum,
    mul_one]

/-- The joint law of $(Z, X)$ under `posteriorChannel pX V` is the swapped joint law of $(X, Z)$. -/
theorem channelJointPMF_posteriorChannel {X Z : Type*} [Fintype X] (pX : PMF X) (V : DiscreteChannel
    X Z) : channelJointPMF (channelOutputPMF pX V) (posteriorChannel pX V) = (channelJointPMF pX
    V).map Prod.swap := by
  ext ⟨z, x⟩; change channelJointPMF (channelOutputPMF pX V) (posteriorChannel pX V) (z, x) =
    (channelJointPMF pX V).map (Equiv.prodComm X Z) (z, x); rw [map_equiv, Equiv.prodComm_symm,
    Equiv.prodComm_apply, channelJointPMF_apply, channelOutputPMF_mul_posteriorChannel_apply,
    channelJointPMF_apply]; rfl

/-- Symmetry of mutual information via the Bayes posterior channel. -/
@[simp] theorem channelMutualInfo_posteriorChannel {X Z : Type*} [Fintype X] [Fintype Z] (pX : PMF
    X) (V : DiscreteChannel X Z) : channelMutualInfo (channelOutputPMF pX V) (posteriorChannel pX V)
    = channelMutualInfo pX V := by
  rw [channelMutualInfo_eq_joint, channelMutualInfo_eq_joint, channelOutputPMF_posteriorChannel,
    channelJointPMF_posteriorChannel, pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
    add_comm]

/-- Two-look conditionally independent broadcast channel $(V, W) : X \to \mathrm{PMF}(Z \times Y)$.
-/
@[expose] def twoLookChannel {X Z Y : Type*} (V : DiscreteChannel X Z)
    (W : DiscreteChannel X Y) : DiscreteChannel X (Z × Y) :=
  fun x ↦ channelJointPMF (V x) (fun _ ↦ W x)

@[simp] theorem twoLookChannel_apply {X Z Y : Type*} (V : DiscreteChannel X Z) (W : DiscreteChannel
    X Y) (x : X) (z : Z) (y : Y) : twoLookChannel V W x (z, y) = V x z * W x y :=
  channelJointPMF_apply (V x) (fun _ ↦ W x) z y

theorem pmfShannonEntropyReal_twoLookChannel_apply {X Z Y : Type*} [Fintype Z] [Fintype Y] (V :
    DiscreteChannel X Z) (W : DiscreteChannel X Y) (x : X) :
    pmfShannonEntropyReal (twoLookChannel V W x) =
      pmfShannonEntropyReal (V x) + pmfShannonEntropyReal (W x) := by
  rw [twoLookChannel, pmfShannonEntropyReal_channelJointPMF, ← Finset.sum_mul,
    (V x).sum_toReal_eq_one, one_mul]

/-- Marginal law of `(Z, Y)` under `twoLookChannel V W` as a composite joint distribution. -/
theorem channelOutputPMF_twoLookChannel_eq_channelJointPMF {X Z Y : Type*} [Fintype X] (pX : PMF X)
    (V : DiscreteChannel X Z) (W : DiscreteChannel X Y) :
    channelOutputPMF pX (twoLookChannel V W) =
      channelJointPMF (channelOutputPMF pX V) (channelComp (posteriorChannel pX V) W) := by
  ext ⟨z, y⟩; rw [channelOutputPMF_apply_fintype, channelJointPMF_apply]; change ∑ x : X, pX x *
    twoLookChannel V W x (z, y) = channelOutputPMF pX V z * channelOutputPMF (posteriorChannel pX V
    z) W y; rw [channelOutputPMF_apply_fintype (posteriorChannel pX V z) W y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [twoLookChannel_apply, ← mul_assoc, ← channelOutputPMF_mul_posteriorChannel_apply, mul_assoc]

/-- **Two-look mutual information decomposition** (Eq. (11) / line 434). -/
theorem channelMutualInfo_twoLookChannel {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    (pX : PMF X) (V : DiscreteChannel X Z) (W : DiscreteChannel X Y) :
    channelMutualInfo pX (twoLookChannel V W) =
      channelMutualInfo pX V + channelMutualInfo pX W -
        channelMutualInfo (channelOutputPMF pX V) (channelComp (posteriorChannel pX V) W) := by
  have hjoint := channelMutualInfo_eq_joint (channelOutputPMF pX V) (channelComp (posteriorChannel
    pX V) W); rw [channelOutputPMF_channelComp, channelOutputPMF_posteriorChannel, ←
    channelOutputPMF_twoLookChannel_eq_channelJointPMF] at hjoint; rw [hjoint,
    channelMutualInfo_def, channelMutualInfo_def, channelMutualInfo_def]
  simp_rw [pmfShannonEntropyReal_twoLookChannel_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Conditional mutual information expansion of `channelMutualInfo pX (twoLookChannel V W)`. -/
theorem channelMutualInfo_twoLookChannel_eq_add_sum {X Z Y : Type*} [Fintype X] [Fintype Z]
    [Fintype Y] (pX : PMF X) (V : DiscreteChannel X Z) (W : DiscreteChannel X Y) :
    channelMutualInfo pX (twoLookChannel V W) =
      channelMutualInfo pX V +
        ∑ z : Z, (channelOutputPMF pX V z).toReal *
          channelMutualInfo (posteriorChannel pX V z) W := by
  rw [channelMutualInfo_twoLookChannel, channelMutualInfo_channelComp,
    channelOutputPMF_posteriorChannel]; ring

theorem channelMutualInfo_twoLookChannel_comm {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    (pX : PMF X) (V : DiscreteChannel X Z) (W : DiscreteChannel X Y) :
    channelMutualInfo pX (twoLookChannel V W) = channelMutualInfo pX (twoLookChannel W V) := by
  have hswap : (fun x ↦ (twoLookChannel V W x).map (Equiv.prodComm Z Y)) = twoLookChannel W V :=
    (by funext x; ext ⟨y, z⟩; rw [map_equiv]; simp [twoLookChannel_apply, mul_comm]); rw [← hswap,
    channelMutualInfo_map_right_of_injective _ _ (Equiv.prodComm Z Y).injective]

/-- **Tensorization of `IsLessCapable` under two-look channel composition**. -/
theorem IsLessCapable.twoLookChannel {X Z₁ Z₂ Y₁ Y₂ : Type*} [Fintype X] [Fintype Z₁] [Fintype Z₂]
    [Fintype Y₁] [Fintype Y₂] {V₁ : DiscreteChannel X Z₁} {V₂ : DiscreteChannel X Z₂}
    {W₁ : DiscreteChannel X Y₁} {W₂ : DiscreteChannel X Y₂} (hV : IsLessCapable V₁ V₂)
    (hW : IsLessCapable W₁ W₂) :
    IsLessCapable (Papers.arxiv_2401_14710.twoLookChannel V₁ W₁)
      (Papers.arxiv_2401_14710.twoLookChannel V₂ W₂) := fun pX ↦ by
  have h1 : channelMutualInfo pX (Papers.arxiv_2401_14710.twoLookChannel V₁ W₁) ≤
      channelMutualInfo pX (Papers.arxiv_2401_14710.twoLookChannel V₁ W₂) := by
    rw [channelMutualInfo_twoLookChannel_eq_add_sum, channelMutualInfo_twoLookChannel_eq_add_sum]
    exact add_le_add_right (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hW _)
      ENNReal.toReal_nonneg) _
  have h2 : channelMutualInfo pX (Papers.arxiv_2401_14710.twoLookChannel W₂ V₁) ≤
      channelMutualInfo pX (Papers.arxiv_2401_14710.twoLookChannel W₂ V₂) := by
    rw [channelMutualInfo_twoLookChannel_eq_add_sum, channelMutualInfo_twoLookChannel_eq_add_sum]
    exact add_le_add_right (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hV _)
      ENNReal.toReal_nonneg) _
  linarith [channelMutualInfo_twoLookChannel_comm pX V₁ W₂,
    channelMutualInfo_twoLookChannel_comm pX W₂ V₂]

/-- The $n$-look repetition channel $W^{\otimes n}$ (Section III, line 384). -/
@[expose] def repetitionChannel {X Y : Type*} (n : ℕ) (W : DiscreteChannel X Y) :
    DiscreteChannel X (Fin n → Y) := fun x ↦ PMF.pi (fun _ : Fin n ↦ W x)

theorem repetitionChannel_apply {X Y : Type*} (n : ℕ) (W : DiscreteChannel X Y) (x : X) :
    repetitionChannel n W x = PMF.pi (fun _ : Fin n ↦ W x) := rfl

theorem repetitionChannel_eq_dmcExtend {X Y : Type*} (n : ℕ) (W : DiscreteChannel X Y) (x : X) :
    repetitionChannel n W x = dmcExtend n W (fun _ : Fin n ↦ x) := rfl

/-- Mutual information over `repetitionChannel n W` equals diagonal `dmcExtend n W` (line 385). -/
theorem channelMutualInfo_repetitionChannel_eq_dmcExtend {X Y : Type*} [Fintype X] [Fintype Y] (n :
    ℕ) (pX : PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel n W) =
    channelMutualInfo (pX.map (fun x (_ : Fin n) ↦ x)) (dmcExtend n W) := (channelMutualInfo_map pX
    (fun x (_ : Fin n) ↦ x) (dmcExtend n W)).symm

theorem channelMutualInfo_repetitionChannel_zero {X Y : Type*} [Fintype X] [Fintype Y] (pX :
    PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel 0 W) = 0 :=
    channelMutualInfo_eq_zero_of_subsingleton_right pX (repetitionChannel 0 W)

@[simp] theorem channelMutualInfo_repetitionChannel_one {X Y : Type*} [Fintype X] [Fintype Y] (pX :
    PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel 1 W) =
    channelMutualInfo pX W := by
  let e : (Fin 1 → Y) ≃ Y := Equiv.funUnique (Fin 1) Y; have hmap : (fun x ↦ (repetitionChannel 1 W
    x).map e) = W := by funext x; ext y; rw [map_equiv]; simp [e, repetitionChannel_apply]
  conv_rhs => rw [← hmap]
  exact (channelMutualInfo_map_right_of_injective _ _ e.injective).symm

private lemma repetitionChannel_succ_eq {X Y : Type*} (n : ℕ) (W : DiscreteChannel X
    Y) : repetitionChannel (n + 1) W = fun x ↦ (twoLookChannel (repetitionChannel n W) W x).map
    ((Equiv.prodComm (Fin n → Y) Y).trans (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Y))) := by
  funext x; ext y; rw [map_equiv]; change repetitionChannel (n + 1) W x y = twoLookChannel
    (repetitionChannel n W) W x (y ∘ Fin.succ, y 0); rw [twoLookChannel_apply,
    repetitionChannel_apply, repetitionChannel_apply, PMF.pi_apply, PMF.pi_apply, mul_comm]; exact
    Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ W x (y i))

/-- **Exact recursive mutual information identity for $(n + 1)$ transmissions** (line 434). -/
theorem channelMutualInfo_repetitionChannel_succ {X Y : Type*} [Fintype X] [Fintype Y] (n : ℕ) (pX :
    PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel (n + 1) W) =
    channelMutualInfo pX (repetitionChannel n W) + channelMutualInfo pX W - channelMutualInfo
    (channelOutputPMF pX (repetitionChannel n W)) (channelComp (posteriorChannel pX
    (repetitionChannel n W)) W) := by
  rw [repetitionChannel_succ_eq, channelMutualInfo_map_right_of_injective _ _ ((Equiv.prodComm _
    _).trans (Fin.consEquiv _)).injective, channelMutualInfo_twoLookChannel]

/-- **Tensorization of `IsLessCapable` for $n$-look repetition channels** (line 393). -/
theorem IsLessCapable.repetitionChannel {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {P :
    DiscreteChannel X Y} {Q : DiscreteChannel X Z} (h : IsLessCapable P Q) (n : ℕ) : IsLessCapable
    (Papers.arxiv_2401_14710.repetitionChannel n P) (Papers.arxiv_2401_14710.repetitionChannel n
    Q) := fun pX ↦ by rw [channelMutualInfo_repetitionChannel_eq_dmcExtend,
                      channelMutualInfo_repetitionChannel_eq_dmcExtend]; exact (h.dmcExtend n) _

/-- Additive upper bound on $n$-look repetition mutual information (Eq. (19), line 386). -/
theorem channelMutualInfo_repetitionChannel_le_mul {X Y : Type*} [Fintype X] [Fintype Y] (n : ℕ) (pX
    : PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel n W) ≤ (n : ℝ) *
    channelMutualInfo pX W := by
  induction n with | zero => simp | succ n ih =>
    rw [channelMutualInfo_repetitionChannel_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul];
      linarith [channelMutualInfo_nonneg (channelOutputPMF pX (repetitionChannel n W)) (channelComp
      (posteriorChannel pX (repetitionChannel n W)) W)]

/-- Source-entropy upper bound on $n$-look repetition mutual information (line 388). -/
theorem channelMutualInfo_repetitionChannel_le_pmfEntropyBase {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (pX : PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel n W) ≤
    pmfEntropyBase 2 pX := channelMutualInfo_le_pmfEntropyBase_two pX (repetitionChannel n W)

/-- Combined upper bound $I(X; Y^n) \le \min\{H_2(p_X), n \, I(p_X, W)\}$ (line 388). -/
theorem channelMutualInfo_repetitionChannel_le_min {X Y : Type*} [Fintype X] [Fintype Y] (n : ℕ) (pX
    : PMF X) (W : DiscreteChannel X Y) : channelMutualInfo pX (repetitionChannel n W) ≤ min
    (pmfEntropyBase 2 pX) ((n : ℝ) * channelMutualInfo pX W) := le_min
    (channelMutualInfo_repetitionChannel_le_pmfEntropyBase n pX W)
    (channelMutualInfo_repetitionChannel_le_mul n pX W)

/-- **Exact $n$-look repetition mutual information of $\mathrm{EC}_e$** (Eq. (20), line 396). -/
theorem channelMutualInfo_repetitionChannel_erasureChannel {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (pX : PMF X) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) : channelMutualInfo pX
    (repetitionChannel n (erasureChannel X e he0 he1)) = (1 - e ^ n) * pmfEntropyBase 2 pX := by
  induction n with | zero => simp | succ n ih =>
    rw [channelMutualInfo_repetitionChannel_succ, channelMutualInfo_channelComp_erasureChannel,
      channelMutualInfo_posteriorChannel, channelMutualInfo_erasureChannel, ih, pow_succ]; ring

/-- The more-capable erasure threshold $C_{\mathrm{MC}}(W)$ (Section III, line 390). -/
def moreCapableErasureThreshold {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] (W :
    DiscreteChannel X Y) : ℝ := sInf {c : ℝ | ∃ (he0 : 0 ≤ 1 - c) (he1 : 1 - c ≤ 1), IsLessCapable W
    (erasureChannel X (1 - c) he0 he1)}

private lemma isLessCapable_erasure0 {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype
    Y] (W : DiscreteChannel X Y) : IsLessCapable W (erasureChannel X (1 - 1) (by norm_num)
    (by norm_num)) := fun pX ↦ by
  rw [channelMutualInfo_erasureChannel]; ring_nf; exact channelMutualInfo_le_pmfEntropyBase_two pX W

theorem moreCapableErasureThreshold_nonneg {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DiscreteChannel X Y) : 0 ≤ moreCapableErasureThreshold W :=
  le_csInf ⟨1, _, _, isLessCapable_erasure0 W⟩ fun _ ⟨_, he1, _⟩ ↦ by linarith

theorem moreCapableErasureThreshold_le_one {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : DiscreteChannel X Y) : moreCapableErasureThreshold W ≤ 1 :=
  csInf_le ⟨0, fun _ ⟨_, he1, _⟩ ↦ by linarith⟩ ⟨_, _, isLessCapable_erasure0 W⟩

/-- The infimum defining $C_{\mathrm{MC}}(W)$ is attained (Section III, line 391). -/
theorem isLessCapable_erasureChannel_moreCapableErasureThreshold {X Y : Type*} [Fintype X]
    [DecidableEq X] [Fintype Y] (W : DiscreteChannel X Y) : IsLessCapable W (erasureChannel X (1 -
    moreCapableErasureThreshold W) (sub_nonneg.mpr (moreCapableErasureThreshold_le_one W))
    (sub_le_self 1 (moreCapableErasureThreshold_nonneg W))) := fun pX ↦ by
  rw [channelMutualInfo_erasureChannel, sub_sub_cancel]
  rcases eq_or_lt_of_le (pmfEntropyBase_nonneg 2 pX) with hH0 | hH_pos
  · rw [← hH0, mul_zero]; linarith [channelMutualInfo_le_pmfEntropyBase_two pX W,
      channelMutualInfo_nonneg pX W]
  · rw [← div_le_iff₀ hH_pos]; refine le_csInf ⟨1, _, _, isLessCapable_erasure0 W⟩
      fun c ⟨_, _, hlc⟩ ↦ (div_le_iff₀ hH_pos).mpr ?_
    have h := hlc pX; rwa [channelMutualInfo_erasureChannel, sub_sub_cancel] at h

/-- **More-capable erasure upper bound on information combining** (Eq. (20), lines 395–397). -/
theorem channelMutualInfo_repetitionChannel_le_moreCapableErasureThreshold {X Y : Type*} [Fintype X]
    [DecidableEq X] [Fintype Y] (n : ℕ) (pX : PMF X) (W : DiscreteChannel X Y) : channelMutualInfo
    pX (repetitionChannel n W) ≤ (1 - (1 - moreCapableErasureThreshold W) ^ n) * pmfEntropyBase 2 pX
    := (((isLessCapable_erasureChannel_moreCapableErasureThreshold W).repetitionChannel n)
    pX).trans_eq (channelMutualInfo_repetitionChannel_erasureChannel n pX _ _ _)

/-! ### Section 2: Input-Dependent SDPI Coefficient and Theorem 2 -/

private lemma exists_fin_ch {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y] (pU : PMF U) (K :
    DiscreteChannel U X) (W : DiscreteChannel X Y) : ∃ (n : ℕ) (q : PMF (Fin n)) (K' :
    DiscreteChannel (Fin n) X), channelOutputPMF q K' = channelOutputPMF pU K ∧ channelMutualInfo q
    K' = channelMutualInfo pU K ∧ channelMutualInfo q (channelComp K' W) = channelMutualInfo pU
    (channelComp K W) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  refine ⟨Fintype.card U, pU.map e, fun i ↦ K (e.symm i), ?_, by simp [channelMutualInfo_map], ?_⟩
  · rw [channelOutputPMF_def, PMF.bind_map, ← channelOutputPMF_def]; congr 1; funext u; simp
  · rw [channelMutualInfo_map]; congr 1; funext u
    exact congrArg (channelComp K W) (e.symm_apply_apply u)

/-- Input-dependent SDPI bound predicate at prior $p_X$ with coefficient $\eta$ (Eq. (4)). -/
@[expose] def HasInputSdpiBound {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (η : ℝ) : Prop :=
  ∀ (n : ℕ) (pU : PMF (Fin n)) (K : DiscreteChannel (Fin n) X),
    channelOutputPMF pU K = pX →
      channelMutualInfo pU (channelComp K W) ≤ η * channelMutualInfo pU K

/-- Universe-polymorphic elimination rule for `HasInputSdpiBound` on any finite type `U`. -/
theorem HasInputSdpiBound.channelMutualInfo_comp_le {U X Y : Type*} [Fintype U] [Fintype X] [Fintype
    Y] {pX : PMF X} {W : DiscreteChannel X Y} {η : ℝ} (h : HasInputSdpiBound pX W η) (pU : PMF U) (K
    : DiscreteChannel U X) (hout : channelOutputPMF pU K = pX) : channelMutualInfo pU (channelComp K
    W) ≤ η * channelMutualInfo pU K := by
  rcases exists_fin_ch pU K W with ⟨n, q, K', hout', hK, hKW⟩; rw [← hK, ← hKW]
  exact h n q K' (hout'.trans hout)

/-- Input-dependent SDPI coefficient $\eta(p_X, W)$ (Section I, Eq. (4), line 208). -/
def inputSdpiCoeff {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) : ℝ
    := sSup {r : ℝ | ∃ (n : ℕ) (pU : PMF (Fin n)) (K : DiscreteChannel (Fin n) X), channelOutputPMF
    pU K = pX ∧ 0 < channelMutualInfo pU K ∧ r = channelMutualInfo pU (channelComp K W) /
    channelMutualInfo pU K}

/-- Input-independent SDPI coefficient $\eta(W)$ (Section I, line 165). -/
def channelSdpiCoeff {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ := sSup {r
    : ℝ | ∃ (n : ℕ) (pU : PMF (Fin n)) (K : DiscreteChannel (Fin n) X), 0 < channelMutualInfo pU K ∧
    r = channelMutualInfo pU (channelComp K W) / channelMutualInfo pU K}

theorem inputSdpiCoeff_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : 0 ≤ inputSdpiCoeff pX W := Real.sSup_nonneg fun _ ⟨_, pU, K, _, hpos, h⟩
    ↦ h ▸ div_nonneg (channelMutualInfo_nonneg pU (channelComp K W)) hpos.le

theorem inputSdpiCoeff_le_one {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : inputSdpiCoeff pX W ≤ 1 := Real.sSup_le (fun _ ⟨_, pU, K, _, hpos, h⟩ ↦ h
    ▸ (div_le_one hpos).mpr (channelMutualInfo_channelComp_le pU K W)) zero_le_one

theorem channelSdpiCoeff_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : 0
    ≤ channelSdpiCoeff W := Real.sSup_nonneg fun _ ⟨_, pU, K, hpos, h⟩ ↦ h ▸ div_nonneg
    (channelMutualInfo_nonneg pU (channelComp K W)) hpos.le

theorem channelSdpiCoeff_le_one {X Y : Type*} [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    channelSdpiCoeff W ≤ 1 := Real.sSup_le (fun _ ⟨_, pU, K, hpos, h⟩ ↦ h ▸ (div_le_one hpos).mpr
    (channelMutualInfo_channelComp_le pU K W)) zero_le_one

theorem inputSdpiCoeff_le_channelSdpiCoeff {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : inputSdpiCoeff pX W ≤ channelSdpiCoeff W := Real.sSup_le (fun _ ⟨n, pU,
    K, _, hpos, h⟩ ↦ le_csSup ⟨1, fun _ ⟨_, pU, K, hp, hr⟩ ↦ hr ▸ (div_le_one hp).mpr
    (channelMutualInfo_channelComp_le pU K W)⟩ ⟨n, pU, K, hpos, h⟩) (channelSdpiCoeff_nonneg W)

/-- The input-dependent SDPI coefficient $\eta(p_X, W)$ satisfies `HasInputSdpiBound pX W`. -/
theorem hasInputSdpiBound_inputSdpiCoeff {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : HasInputSdpiBound pX W (inputSdpiCoeff pX W) := fun n pU K hout ↦ by
  rcases eq_or_lt_of_le (channelMutualInfo_nonneg pU K) with h0 | hpos
  · rw [← h0, mul_zero]; linarith [(channelMutualInfo_channelComp_le pU K W).trans_eq h0.symm,
      channelMutualInfo_nonneg pU (channelComp K W)]
  · rw [← div_le_iff₀ hpos]; exact le_csSup ⟨1, fun _ ⟨_, pU, K, _, hp, hr⟩ ↦ hr ▸ (div_le_one
      hp).mpr (channelMutualInfo_channelComp_le pU K W)⟩ ⟨n, pU, K, hout, hpos, rfl⟩

/-- Any $\eta \ge \eta(p_X, W)$ satisfies `HasInputSdpiBound pX W η`. -/
theorem hasInputSdpiBound_of_inputSdpiCoeff_le {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X} {W
    : DiscreteChannel X Y} {η : ℝ} (hη : inputSdpiCoeff pX W ≤ η) : HasInputSdpiBound pX W η := fun
    n pU K hout ↦ (hasInputSdpiBound_inputSdpiCoeff pX W n pU K hout).trans
    (mul_le_mul_of_nonneg_right hη (channelMutualInfo_nonneg pU K))

/-- Any $\eta \ge 0$ satisfying `HasInputSdpiBound pX W η` upper-bounds `inputSdpiCoeff pX W`. -/
theorem inputSdpiCoeff_le_of_hasInputSdpiBound {X Y : Type*} [Fintype X] [Fintype Y] {pX : PMF X} {W
    : DiscreteChannel X Y} {η : ℝ} (hη0 : 0 ≤ η) (h : HasInputSdpiBound pX W η) : inputSdpiCoeff pX
    W ≤ η := Real.sSup_le (fun _ ⟨n, pU, K, hout, hpos, hr⟩ ↦ hr ▸ (div_le_iff₀ hpos).mpr (h n pU K
    hout)) hη0

/-- The ratio $\alpha(p_X, W, \eta) = \frac{I(p_X, W)}{\eta H_2(p_X)}$ (Eq. (22), line 418). -/
@[expose] def infoCombiningAlpha {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (W : DiscreteChannel X Y) (η : ℝ) : ℝ :=
  channelMutualInfo pX W / (η * pmfEntropyBase 2 pX)

/-- **Recursive SDPI lower bound for information combining** (Eqs. (23)–(24), lines 435–437). -/
theorem repetitionChannel_succ_ge_of_hasInputSdpiBound {X Y : Type*} [Fintype X] [Fintype Y] (pX :
    PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : HasInputSdpiBound pX W η) (n : ℕ) : (1 - η) *
    channelMutualInfo pX (repetitionChannel n W) + channelMutualInfo pX W ≤ channelMutualInfo pX
    (repetitionChannel (n + 1) W) := by
  rw [channelMutualInfo_repetitionChannel_succ]; have hsdpi := hη.channelMutualInfo_comp_le
    (channelOutputPMF pX (repetitionChannel n W)) (posteriorChannel pX (repetitionChannel n W))
    (channelOutputPMF_posteriorChannel pX (repetitionChannel n W)); rw
    [channelMutualInfo_posteriorChannel] at hsdpi; linarith

/-- **Theorem 2 (Cancellation-free form, Section I, Eq. (3), line 203, and Section III)**. -/
theorem thm_combining_div {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X
    Y) {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1) (hη : HasInputSdpiBound pX W η) (n : ℕ) :
    channelMutualInfo pX W / η * (1 - (1 - η) ^ n) ≤ channelMutualInfo pX (repetitionChannel n W) :=
    by
  induction n with | zero => simp | succ n ih =>
    have hstep := repetitionChannel_succ_ge_of_hasInputSdpiBound pX W hη n; have hmul :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hη1); have halg : channelMutualInfo pX W / η * (1
      - (1 - η) ^ (n + 1)) = (1 - η) * (channelMutualInfo pX W / η * (1 - (1 - η) ^ n)) +
      channelMutualInfo pX W := (by have := hη_pos.ne'; rw [pow_succ]; field_simp; ring); linarith

/-- **Theorem 2 (`\label{thm:combining}`, Section III, Eqs. (21)–(22), line 410)**. -/
theorem thm_combining {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1) (hη : inputSdpiCoeff pX W ≤ η) (n : ℕ) :
    infoCombiningAlpha pX W η * (1 - (1 - η) ^ n) * pmfEntropyBase 2 pX ≤ channelMutualInfo pX
    (repetitionChannel n W) := by
  rcases eq_or_lt_of_le (pmfEntropyBase_nonneg 2 pX) with hH0 | hH_pos <;>
    [(rw [← hH0, mul_zero]; exact channelMutualInfo_nonneg pX (repetitionChannel n W)); skip]
  have hdiv := thm_combining_div pX W hη_pos hη1 (hasInputSdpiBound_of_inputSdpiCoeff_le hη) n;
    have heq : infoCombiningAlpha pX W η * (1 - (1 - η) ^ n) * pmfEntropyBase 2 pX =
    channelMutualInfo pX W / η * (1 - (1 - η) ^ n) :=
    (by unfold infoCombiningAlpha; have := hH_pos.ne'; have := hη_pos.ne'; field_simp); rwa [heq]

/-- Theorem 2 stated directly under `HasInputSdpiBound pX W η`. -/
theorem thm_combining_of_hasInputSdpiBound {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1) (hη : HasInputSdpiBound pX W η) (n :
    ℕ) : infoCombiningAlpha pX W η * (1 - (1 - η) ^ n) * pmfEntropyBase 2 pX ≤ channelMutualInfo pX
    (repetitionChannel n W) := thm_combining pX W hη_pos hη1 (inputSdpiCoeff_le_of_hasInputSdpiBound
    hη_pos.le hη) n

/-- **Exponential lower bound on information combining** (Section I, Eq. (5), line 212). -/
theorem exp_bound_repetitionChannel_of_hasInputSdpiBound {X Y : Type*} [Fintype X] [Fintype Y] (pX :
    PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1) (hη : HasInputSdpiBound
    pX W η) (n : ℕ) : (1 - Real.exp (-(n : ℝ) * η)) / η * channelMutualInfo pX W ≤ channelMutualInfo
    pX (repetitionChannel n W) := by
  have h1e : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hpow : (1 - η) ^ n ≤ Real.exp (-(n : ℝ) * η) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hη1) h1e n).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  rw [show (1 - Real.exp (-(n : ℝ) * η)) / η * channelMutualInfo pX W =
    channelMutualInfo pX W / η * (1 - Real.exp (-(n : ℝ) * η)) by ring]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1)
    (div_nonneg (channelMutualInfo_nonneg pX W) hη_pos.le)).trans
    (thm_combining_div pX W hη_pos hη1 hη n)

/-! ### Section 3: Remark 3 (Information Bottleneck and $\alpha \le 1$) -/

/-- Reverse-side data processing inequality: $I(p_U, K \circ W) \le I(p_U K, W)$. -/
theorem channelMutualInfo_channelComp_le_right {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (pU : PMF U) (K : DiscreteChannel U X) (W : DiscreteChannel X Y) : channelMutualInfo pU
    (channelComp K W) ≤ channelMutualInfo (channelOutputPMF pU K) W := by
  rw [channelMutualInfo_channelComp]; linarith [Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) ↦
    mul_nonneg (ENNReal.toReal_nonneg (a := pU u)) (channelMutualInfo_nonneg (K u) W)]

theorem channelMutualInfo_pure_right {X : Type*} [Fintype X] (pX : PMF X) :
    channelMutualInfo pX (PMF.pure : DiscreteChannel X X) = pmfEntropyBase 2 pX := by
  rw [channelMutualInfo_def, channelOutputPMF_def, PMF.bind_pure, pmfEntropyBase_def,
    Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
  simp [pmfShannonEntropyReal_pure]

@[simp] theorem channelComp_pure_left {X Y : Type*} (W : DiscreteChannel X Y) : channelComp
    (PMF.pure : DiscreteChannel X X) W = W := funext fun x ↦ PMF.pure_bind x W

/-- The Information Bottleneck curve $\mathrm{IB}_{p_X, W}(R)$ (Section III, Remark 3, line 453). -/
def infoBottleneck {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) (R :
    ℝ) : ℝ := sSup {v : ℝ | ∃ (n : ℕ) (pU : PMF (Fin n)) (K : DiscreteChannel (Fin n) X),
    channelOutputPMF pU K = pX ∧ channelMutualInfo pU K ≤ R ∧ v = channelMutualInfo pU (channelComp
    K W)}

/-- At $R = 0$, $\mathrm{IB}_{p_X, W}(0) = 0$ (Section III, Remark 3, line 455). -/
@[simp] theorem infoBottleneck_zero {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : infoBottleneck pX W 0 = 0 := le_antisymm (Real.sSup_le (fun _ ⟨_, pU, K,
    _, hle0, h⟩ ↦ h ▸ (channelMutualInfo_channelComp_le pU K W).trans hle0) le_rfl)
    (Real.sSup_nonneg fun _ ⟨_, pU, K, _, _, h⟩ ↦ h ▸ channelMutualInfo_nonneg pU (channelComp K W))

/-- At $R = H_2(p_X)$, $\mathrm{IB}_{p_X, W}(H_2(p_X)) = I(p_X, W)$ (Remark 3, line 455). -/
@[simp] theorem infoBottleneck_pmfEntropyBase {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W
    : DiscreteChannel X Y) : infoBottleneck pX W (pmfEntropyBase 2 pX) = channelMutualInfo pX W :=
    by
  refine le_antisymm (Real.sSup_le (fun _ ⟨_, pU, K, hout, _, h⟩ ↦ h ▸
    (channelMutualInfo_channelComp_le_right pU K W).trans_eq (by rw [hout]))
    (channelMutualInfo_nonneg pX W)) ?_
  rcases exists_fin_ch pX (PMF.pure : DiscreteChannel X X) W with ⟨n, q, K', hout, hK, hKW⟩
  rw [channelOutputPMF_def pX, PMF.bind_pure] at hout
  rw [channelMutualInfo_pure_right] at hK
  rw [channelComp_pure_left] at hKW
  exact le_csSup ⟨channelMutualInfo pX W, fun _ ⟨_, pU, K, ho, _, h⟩ ↦ h ▸
    (channelMutualInfo_channelComp_le_right pU K W).trans_eq (by rw [ho])⟩
    ⟨n, q, K', hout, hK.le, hKW.symm⟩

/-- Under `HasInputSdpiBound pX W η`, $I(p_X, W) \le \eta H_2(p_X)$ (Remark 3, Eq. (26)). -/
theorem channelMutualInfo_le_mul_pmfEntropyBase_of_hasInputSdpiBound {X Y : Type*} [Fintype X]
    [Fintype Y] (pX : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : HasInputSdpiBound pX W η) :
    channelMutualInfo pX W ≤ η * pmfEntropyBase 2 pX := by
  simpa [channelMutualInfo_pure_right] using
    hη.channelMutualInfo_comp_le pX (PMF.pure : DiscreteChannel X X) (PMF.bind_pure pX)

/-- **Remark 3 (Eq. (26), line 457)**: $I(p_X, W) / H_2(p_X) \le \eta(p_X, W)$. -/
theorem div_pmfEntropyBase_le_inputSdpiCoeff {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) : channelMutualInfo pX W / pmfEntropyBase 2 pX ≤ inputSdpiCoeff pX W := by
  rcases eq_or_lt_of_le (pmfEntropyBase_nonneg 2 pX) with hH0 | hH_pos <;>
    [(rw [← hH0, div_zero]; exact inputSdpiCoeff_nonneg pX W);
      exact (div_le_iff₀ hH_pos).mpr (channelMutualInfo_le_mul_pmfEntropyBase_of_hasInputSdpiBound
        pX W (hasInputSdpiBound_inputSdpiCoeff pX W))]

/-- **Remark 3 ($\alpha \le 1$, line 460)**: under `HasInputSdpiBound pX W η`, $\alpha \le 1$. -/
theorem infoCombiningAlpha_le_one {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X) (W :
    DiscreteChannel X Y) {η : ℝ} (hη_pos : 0 < η) (hη : HasInputSdpiBound pX W η) :
    infoCombiningAlpha pX W η ≤ 1 := by
  unfold infoCombiningAlpha; rcases eq_or_lt_of_le (pmfEntropyBase_nonneg 2 pX) with hH0 | hH_pos
    <;> [(rw [← hH0, mul_zero, div_zero]; exact zero_le_one);
      exact (div_le_one (mul_pos hη_pos hH_pos)).mpr
        (channelMutualInfo_le_mul_pmfEntropyBase_of_hasInputSdpiBound pX W hη)]

/-! ### Section 4: Remark 4 ($P_X = \mathrm{Bern}(1/2)$ and $W = \mathrm{BSC}^{(t)}$) -/

/-- For any $n$-bit input law, $I_{\mathrm{BSC}}^{(t)} \le I_{\mathrm{BEC}}^{(t)}$ (line 177). -/
theorem bscMutualInfo_le_becMutualInfo (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : PMF (Fin n → ZMod 2)) : bscMutualInfo n t p ≤ becMutualInfo n t ht0 ht1 p :=
  ((isLessCapable_bscChannel_becChannel ht0 ht1 ht0 ht1 le_rfl).dmcExtend n) p

/-- Any binary prior $p_X$ satisfies `HasInputSdpiBound` for `bscChannel t` and `bscSdpiCoeff t`. -/
theorem hasInputSdpiBound_bscChannel (pX : PMF (ZMod 2)) (t : ℝ) : HasInputSdpiBound pX (bscChannel
    t) (bscSdpiCoeff t) := fun _ pU K _ ↦ channelMutualInfo_channelComp_bscChannel_le pU K t

theorem inputSdpiCoeff_bscChannel_le (pX : PMF (ZMod 2)) (t : ℝ) : inputSdpiCoeff pX (bscChannel t)
    ≤ bscSdpiCoeff t := inputSdpiCoeff_le_of_hasInputSdpiBound (bscSdpiCoeff_nonneg t)
    (hasInputSdpiBound_bscChannel pX t)

@[simp] theorem infoCombiningAlpha_uniformFintype_bscChannel {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    infoCombiningAlpha (PMF.uniformFintype (ZMod 2)) (bscChannel t) (bscSdpiCoeff t) =
    bscCapSdpiRatio t := by
  rw [infoCombiningAlpha, channelMutualInfo_uniformFintype_bscChannel ht0 ht1,
    pmfEntropyBase_two_uniformFintype_zmod2, mul_one, bscCapSdpiRatio_def]

/-- Exact $n$-look repetition mutual information over $\mathrm{BEC}(t)$: $(1 - (1 - t)^n) H_2$. -/
theorem channelMutualInfo_repetitionChannel_becChannel (n : ℕ) (pX : PMF (ZMod 2)) {t : ℝ} (ht0 : 0
    ≤ t) (ht1 : t ≤ 1) : channelMutualInfo pX (repetitionChannel n (becChannel t ht0 ht1)) = (1 - (1
    - t) ^ n) * pmfEntropyBase 2 pX := channelMutualInfo_repetitionChannel_erasureChannel n pX (1 -
    t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

/-- For $X \sim \mathrm{Bern}(1/2)$, $I_{\mathrm{BEC}}^{(t)}(X; Y^n) = 1 - (1 - t)^n$ (Eq. (28)). -/
@[simp] theorem channelMutualInfo_uniformFintype_repetitionChannel_becChannel (n : ℕ) {t : ℝ} (ht0 :
    0 ≤ t) (ht1 : t ≤ 1) : channelMutualInfo (PMF.uniformFintype (ZMod 2)) (repetitionChannel n
    (becChannel t ht0 ht1)) = 1 - (1 - t) ^ n := by
  rw [channelMutualInfo_repetitionChannel_becChannel, pmfEntropyBase_two_uniformFintype_zmod2,
    mul_one]

/-- **Remark 4 two-sided bounds comparing BSC and BEC repetition mutual information** (Eq. (27)). -/
theorem remark4_bsc_bec_repetition_bounds (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let pX := PMF.uniformFintype (ZMod 2)
    bscCapSdpiRatio t * channelMutualInfo pX (repetitionChannel n (becChannel t ht0 ht1)) ≤
        channelMutualInfo pX (repetitionChannel n (bscChannel t)) ∧
      channelMutualInfo pX (repetitionChannel n (bscChannel t)) ≤
        channelMutualInfo pX (repetitionChannel n (becChannel t ht0 ht1)) := by
  intro pX
  refine ⟨?_, ((isLessCapable_bscChannel_becChannel ht0 ht1 ht0 ht1 le_rfl).repetitionChannel n) pX⟩
  rw [channelMutualInfo_uniformFintype_repetitionChannel_becChannel]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> [simp [channelMutualInfo_nonneg]; skip]
  have heta_pos : 0 < bscSdpiCoeff t := bscSdpiCoeff_pos ht_pos ht1; have heta_le1 : bscSdpiCoeff
    t ≤ 1 := bscSdpiCoeff_le_one t; have hthm := thm_combining_of_hasInputSdpiBound pX (bscChannel
    t) heta_pos heta_le1 (hasInputSdpiBound_bscChannel pX t) n; rw
    [infoCombiningAlpha_uniformFintype_bscChannel ht0 ht1,
    pmfEntropyBase_two_uniformFintype_zmod2, mul_one] at hthm; have hpow : (1 - bscSdpiCoeff t) ^
    n ≤ (1 - t) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr heta_le1) (sub_le_sub_left
    (le_bscSdpiCoeff ht0 ht1) 1) n; exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1)
    (bscCapSdpiRatio_nonneg ht_pos ht1)).trans hthm

/-- **Remark 4 universal lower bound on BSC repetition mutual information** (Eq. (28), line 473). -/
theorem remark4_universal_bsc_repetition_lower_bound (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.logb 2 (Real.exp 1) / 2 * (1 - (1 - t) ^ n) ≤ channelMutualInfo (PMF.uniformFintype (ZMod
    2)) (repetitionChannel n (bscChannel t)) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> [simp [channelMutualInfo_nonneg]; skip]
  have h27 := (remark4_bsc_bec_repetition_bounds n ht0 ht1).1; rw
    [channelMutualInfo_uniformFintype_repetitionChannel_becChannel] at h27; have h1mt : 0 ≤ 1 - (1
    - t) ^ n := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)); exact
    (mul_le_mul_of_nonneg_right (half_logb_exp_lt_bscCapSdpiRatio ht_pos ht1).le h1mt).trans h27

/-- Strict form of Eq. (28) for $t \in (0, 1]$ and $n \ge 1$ (Section III, Remark 4, line 473). -/
theorem remark4_universal_bsc_repetition_lt {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    : Real.logb 2 (Real.exp 1) / 2 * (1 - (1 - t) ^ n) < channelMutualInfo (PMF.uniformFintype (ZMod
    2)) (repetitionChannel n (bscChannel t)) := by
  have h27 := (remark4_bsc_bec_repetition_bounds n ht0.le ht1).1; rw
    [channelMutualInfo_uniformFintype_repetitionChannel_becChannel] at h27; have h1mt : 0 < 1 - (1 -
    t) ^ n := sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr ht1) (sub_lt_self 1 ht0) (by omega)); exact
    (mul_lt_mul_of_pos_right (half_logb_exp_lt_bscCapSdpiRatio ht0 ht1) h1mt).trans_le h27

end Papers.arxiv_2401_14710

end
