module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.MultipartiteIC
public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tripartite Random Access Code Protocol and Exact Slice Mutual Information

Symmetric binary channel information function $\Phi(t) = 1 - h_2((1 + t)/2)$ and log-function
$f_\phi(t)$, concrete tripartite $(N=3, n=2)$ random access code probability space `ProtocolSample3`
and joint distribution `tripartiteRACPMF`, refutation of the GHZ-like box `ghzPR3` against both
summed and per-sender multipartite $\mathcal{IC}$, exact 5-bit projected distribution and
closed-form mutual information formulas on `slice3D` and `isotropicBox3`, and comparison with the
unrefined multipartite criterion lacking $\mathbf{M'}$.

## Main declarations

- `phiInfo`, `fPhi`, `weightedPhi`, `phiInfo_eq_fPhi_div`, `phiInfo_eq_infoCapacity_bsc`,
  `infoCapacity_bsc_zero`.
- `ProtocolSample3`, `tripartiteRACPMF`, `tripartiteRACPMF_apply`, `toReal_tripartiteRACPMF_apply`,
  `shannonEntropyBits_pX_tripartiteRACPMF`, `mutualInfoBits_pX_one_zero_tripartiteRACPMF`.
- `ghzPR3_protocol_mi`, `ghzPR3_violates_tripartiteIC_perSender`, `ghzPR3_violates_tripartiteIC`.
- `slice3D_protocol_fiveBit_law`, `slice3D_protocol_mi_sender0`, `slice3D_protocol_mi_sender1`,
  `isotropicBox3_protocol_mi_sender0`, `isotropicBox3_protocol_mi_sender1`.
- `isotropicBox3_protocol_without_msg_mi_zero`, `isotropicBox3_1_0_without_msg_mi_zero`,
  `isotropicBox3_0_1_without_msg_mi_zero`, `isotropicBox3_1_0_violates_perSender0`,
  `isotropicBox3_0_1_violates_perSender1`.
- `PerSenderProtocolIC`, `perSenderProtocolIC_implies_summed`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`):
- Lines 187–195 (`\label{eq:multipartite_IC}` and $N=3, n=2$ GHZ-PR protocol): `tripartiteRACPMF`,
  `ghzPR3_protocol_mi`, `ghzPR3_violates_tripartiteIC_perSender`, `ghzPR3_violates_tripartiteIC`.
- Lines 228–232 (`\label{eq:tripartite_IC}`): `phiInfo`, `phiInfo_eq_infoCapacity_bsc`,
  `slice3D_protocol_mi_sender0`, `slice3D_protocol_mi_sender1`.
- Supplementary Material line 518 (`\label{ap1:seven}`):
  `isotropicBox3_protocol_without_msg_mi_zero`, `isotropicBox3_1_0_without_msg_mi_zero`,
  `isotropicBox3_0_1_without_msg_mi_zero`, `isotropicBox3_1_0_violates_perSender0`,
  `isotropicBox3_0_1_violates_perSender1`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### Symmetric binary channel information function `phiInfo` and `fPhi` -/

section SymmetricChannelInfo

private lemma log_two_pos_prot : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Symmetry of base-$2$ binary entropy: $h_2(1 - p) = h_2(p)$. -/
theorem bitEntropy_one_sub (p : ℝ) : bitEntropy (1 - p) = bitEntropy p := by
  rw [bitEntropy_def, bitEntropy_def, Real.qaryEntropyBase_def, Real.qaryEntropyBase_def,
    Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_one_sub]

/-- Symmetric binary channel capacity function $\Phi(t) = 1 - h_2((1 + t)/2)$. -/
@[expose] noncomputable def phiInfo (t : ℝ) : ℝ := 1 - bitEntropy ((1 + t) / 2)

/-- Definitional unfolding of `phiInfo`. -/
lemma phiInfo_def (t : ℝ) : phiInfo t = 1 - bitEntropy ((1 + t) / 2) := rfl

/-- Evenness of `phiInfo`: $\Phi(-t) = \Phi(t)$. -/
@[simp] theorem phiInfo_neg (t : ℝ) : phiInfo (-t) = phiInfo t := by
  rw [phiInfo_def, phiInfo_def, show (1 + -t) / 2 = 1 - (1 + t) / 2 by ring, bitEntropy_one_sub]

/-- Value at zero: $\Phi(0) = 0$. -/
@[simp] theorem phiInfo_zero : phiInfo 0 = 0 := by
  rw [phiInfo_def, add_zero, one_div, bitEntropy_def]; norm_num [Real.qaryEntropyBase_two_half]

/-- Value at one: $\Phi(1) = 1$. -/
@[simp] theorem phiInfo_one : phiInfo 1 = 1 := by
  rw [phiInfo_def, bitEntropy_def]; norm_num [Real.qaryEntropyBase_one]

/-- Value at minus one: $\Phi(-1) = 1$. -/
theorem phiInfo_neg_one : phiInfo (-1) = 1 := by rw [phiInfo_neg, phiInfo_one]

/-- Nonnegativity of `phiInfo` on $[-1, 1]$. -/
theorem phiInfo_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ phiInfo t := by
  rw [abs_le] at ht; rw [phiInfo_def, bitEntropy_def]
  linarith [Real.qaryEntropyBase_le_one (q := 2) (by decide) (x := (1 + t) / 2)
    (by linarith) (by linarith)]

/-- Upper bound `phiInfo t ≤ 1` on $[-1, 1]$. -/
theorem phiInfo_le_one {t : ℝ} (ht : |t| ≤ 1) : phiInfo t ≤ 1 := by
  rw [abs_le] at ht; rw [phiInfo_def, bitEntropy_def]
  linarith [Real.qaryEntropyBase_nonneg 2 (x := (1 + t) / 2) (by linarith) (by linarith)]

/-- Auxiliary symmetric entropy-difference function
$f_\phi(t) = (1 + t)\ln(1 + t) + (1 - t)\ln(1 - t)$. -/
@[expose] noncomputable def fPhi (t : ℝ) : ℝ :=
  (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)

/-- Definitional unfolding of `fPhi`. -/
lemma fPhi_def (t : ℝ) : fPhi t = (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := rfl

/-- Evenness of `fPhi`: $f_\phi(-t) = f_\phi(t)$. -/
@[simp] theorem fPhi_neg (t : ℝ) : fPhi (-t) = fPhi t := by
  rw [fPhi_def, fPhi_def, show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, add_comm]

/-- Value at zero: $f_\phi(0) = 0$. -/
@[simp] theorem fPhi_zero : fPhi 0 = 0 := by simp [fPhi_def]

/-- Value at one: $f_\phi(1) = 2 \ln 2$. -/
@[simp] theorem fPhi_one : fPhi 1 = 2 * Real.log 2 := by simp [fPhi_def]; ring

/-- Exact identity $\Phi(t) = f_\phi(t) / (2 \ln 2)$. -/
theorem phiInfo_eq_fPhi_div (t : ℝ) : phiInfo t = fPhi t / (2 * Real.log 2) := by
  have hhalf : ∀ u : ℝ, (u / 2) * Real.log (u / 2) = (u * Real.log u - u * Real.log 2) / 2 :=
    fun u ↦ by by_cases hu : u = 0 <;> [simp [hu]; (rw [Real.log_div hu (by norm_num)]; ring)]
  rw [phiInfo_def, bitEntropy_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, fPhi_def]
  simp only [Real.negMulLog_def]
  rw [show 1 - (1 + t) / 2 = (1 - t) / 2 by ring,
    show -((1 + t) / 2) * Real.log ((1 + t) / 2) = -((1 + t) / 2 * Real.log ((1 + t) / 2))
      by ring,
    show -((1 - t) / 2) * Real.log ((1 - t) / 2) = -((1 - t) / 2 * Real.log ((1 - t) / 2))
      by ring,
    hhalf (1 + t), hhalf (1 - t)]
  have hlog2 : Real.log 2 ≠ 0 := log_two_pos_prot.ne'
  field_simp [hlog2]; ring

/-- Link between `phiInfo` and the information capacity of `binarySymmetricChannel`:
$\Phi(1 - 2\varepsilon) = C(\mathrm{BSC}(\varepsilon))$. -/
theorem phiInfo_eq_infoCapacity_bsc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    phiInfo (1 - 2 * ε) = infoCapacity (binarySymmetricChannel ε hε0 hε1) := by
  rw [phiInfo_def, show (1 + (1 - 2 * ε)) / 2 = 1 - ε by ring, bitEntropy_one_sub, bitEntropy_def,
    infoCapacity_binarySymmetricChannel ε hε0 hε1]

/-- Information capacity of the noiseless binary symmetric channel $\mathrm{BSC}(0)$ equals $1$.
-/
theorem infoCapacity_bsc_zero :
    infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) = 1 := by
  rw [← phiInfo_eq_infoCapacity_bsc le_rfl zero_le_one]; simp

/-- Total weighted binary channel capacity $\mathrm{weightedPhi}(w, a) = w\,\Phi(a/w)$ (returning
$0$ when $w = 0$). -/
@[expose] noncomputable def weightedPhi (w num : ℝ) : ℝ :=
  if w = 0 then 0 else w * phiInfo (num / w)

/-- Definitional unfolding of `weightedPhi`. -/
lemma weightedPhi_def (w num : ℝ) :
    weightedPhi w num = if w = 0 then 0 else w * phiInfo (num / w) := rfl

@[simp] theorem weightedPhi_zero_left (num : ℝ) : weightedPhi 0 num = 0 := by simp [weightedPhi_def]

@[simp] theorem weightedPhi_zero_right (w : ℝ) : weightedPhi w 0 = 0 := by
  rw [weightedPhi_def]; split_ifs <;> simp

@[simp] theorem weightedPhi_one_one : weightedPhi 1 1 = 1 := by rw [weightedPhi_def]; simp

/-- Evaluation of `weightedPhi` away from $w = 0$. -/
theorem weightedPhi_of_ne_zero {w : ℝ} (hw : w ≠ 0) (num : ℝ) :
    weightedPhi w num = w * phiInfo (num / w) := by simp [weightedPhi_def, hw]

/-- Evenness in the numerator: $\mathrm{weightedPhi}(w, -a) = \mathrm{weightedPhi}(w, a)$. -/
theorem weightedPhi_neg_right (w num : ℝ) : weightedPhi w (-num) = weightedPhi w num := by
  rw [weightedPhi_def, weightedPhi_def]; split_ifs <;> [rfl; rw [neg_div, phiInfo_neg]]

/-- Positive homogeneity of `weightedPhi`: for $c > 0$,
$\mathrm{weightedPhi}(cw, ca) = c\,\mathrm{weightedPhi}(w, a)$. -/
theorem weightedPhi_mul_pos {c : ℝ} (hc : 0 < c) (w num : ℝ) :
    weightedPhi (c * w) (c * num) = c * weightedPhi w num := by
  rw [weightedPhi_def, weightedPhi_def]
  by_cases hw : w = 0
  · simp [hw]
  · have hcw : c * w ≠ 0 := mul_ne_zero hc.ne' hw
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcw),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw), mul_div_mul_left _ _ hc.ne', mul_assoc]

end SymmetricChannelInfo

/-! ### Concrete tripartite $(N = 3, n = 2)$ RAC protocol (`tripartiteRACPMF`) -/

section TripartiteRACProtocol

/-- Joint sample space of the tripartite $(N=3, n=2)$ RAC protocol:
`((x10, x11), (x20, x21), (a, b, e), (m'1, m'2))`. -/
abbrev ProtocolSample3 : Type :=
  (Bool × Bool) × (Bool × Bool) × (Bool × Bool × Bool) × (Bool × Bool)

/-- Sender $\mathcal{A}$'s bit $X_0^0$. -/
@[expose] def pX10 (s : ProtocolSample3) : Bool := s.1.1
/-- Sender $\mathcal{A}$'s bit $X_1^0$. -/
@[expose] def pX11 (s : ProtocolSample3) : Bool := s.1.2
/-- Sender $\mathcal{E}$'s bit $X_0^1$. -/
@[expose] def pX20 (s : ProtocolSample3) : Bool := s.2.1.1
/-- Sender $\mathcal{E}$'s bit $X_1^1$. -/
@[expose] def pX21 (s : ProtocolSample3) : Bool := s.2.1.2
/-- Alice's box outcome $a$. -/
@[expose] def pA (s : ProtocolSample3) : Bool := s.2.2.1.1
/-- Bob's box outcome $b$. -/
@[expose] def pB (s : ProtocolSample3) : Bool := s.2.2.1.2.1
/-- Eve's box outcome $e$. -/
@[expose] def pE (s : ProtocolSample3) : Bool := s.2.2.1.2.2
/-- Received noisy bit $M'_1$ from $\mathcal{A}$ to $\mathcal{B}$. -/
@[expose] def pM'1 (s : ProtocolSample3) : Bool := s.2.2.2.1
/-- Received noisy bit $M'_2$ from $\mathcal{E}$ to $\mathcal{B}$. -/
@[expose] def pM'2 (s : ProtocolSample3) : Bool := s.2.2.2.2
/-- Bob's parity guess $G_j = M'_1 \oplus M'_2 \oplus b$. -/
@[expose] def pGuess (s : ProtocolSample3) : Bool := xor (xor (pM'1 s) (pM'2 s)) (pB s)
/-- Indexed input bit $X_j^k$ for sender $k \in \{0, 1\}$ and round $j \in \{0, 1\}$. -/
@[expose] def pX (k j : Fin 2) (s : ProtocolSample3) : Bool :=
  if k = 0 then (if j = 0 then pX10 s else pX11 s) else (if j = 0 then pX20 s else pX21 s)
/-- Bob's box input $y$ for round $j \in \{0, 1\}$ (`false` for $j = 0$, `true` for $j = 1$). -/
@[expose] def roundInput (j : Fin 2) : Bool := decide (j = 1)

@[simp] lemma pX10_apply (s : ProtocolSample3) : pX10 s = s.1.1 := rfl
@[simp] lemma pX11_apply (s : ProtocolSample3) : pX11 s = s.1.2 := rfl
@[simp] lemma pX20_apply (s : ProtocolSample3) : pX20 s = s.2.1.1 := rfl
@[simp] lemma pX21_apply (s : ProtocolSample3) : pX21 s = s.2.1.2 := rfl
@[simp] lemma pA_apply (s : ProtocolSample3) : pA s = s.2.2.1.1 := rfl
@[simp] lemma pB_apply (s : ProtocolSample3) : pB s = s.2.2.1.2.1 := rfl
@[simp] lemma pE_apply (s : ProtocolSample3) : pE s = s.2.2.1.2.2 := rfl
@[simp] lemma pM'1_apply (s : ProtocolSample3) : pM'1 s = s.2.2.2.1 := rfl
@[simp] lemma pM'2_apply (s : ProtocolSample3) : pM'2 s = s.2.2.2.2 := rfl
@[simp] lemma pGuess_apply (s : ProtocolSample3) :
    pGuess s = xor (xor (pM'1 s) (pM'2 s)) (pB s) := rfl
lemma pX_def (k j : Fin 2) (s : ProtocolSample3) :
    pX k j s = if k = 0 then (if j = 0 then pX10 s else pX11 s)
      else (if j = 0 then pX20 s else pX21 s) := rfl
@[simp] lemma pX_zero_zero (s : ProtocolSample3) : pX 0 0 s = pX10 s := rfl
@[simp] lemma pX_zero_one (s : ProtocolSample3) : pX 0 1 s = pX11 s := rfl
@[simp] lemma pX_one_zero (s : ProtocolSample3) : pX 1 0 s = pX20 s := rfl
@[simp] lemma pX_one_one (s : ProtocolSample3) : pX 1 1 s = pX21 s := rfl
@[simp] lemma roundInput_zero : roundInput 0 = false := rfl
@[simp] lemma roundInput_one : roundInput 1 = true := rfl

private lemma boxOutcome_sum_eq_one (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (x y z : Bool) :
    ∑ abe : Bool × Bool × Bool, ENNReal.ofReal (p x y z abe.1 abe.2.1 abe.2.2) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun abe _ ↦
    ((isTripartiteCorr_iff p).1 hp).1 x y z abe.1 abe.2.1 abe.2.2)]
  simp only [Fintype.sum_prod_type]
  rw [((isTripartiteCorr_iff p).1 hp).2 x y z, ENNReal.ofReal_one]

/-- Joint probability mass function `tripartiteRACPMF` of the tripartite $(N=3, n=2)$ RAC
protocol on valid correlation `p` with Bob input `y` and BSC noise rates `ε₁, ε₂ ∈ [0, 1]`. -/
noncomputable def tripartiteRACPMF (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : PMF ProtocolSample3 :=
  (PMF.uniformFintype ((Bool × Bool) × (Bool × Bool))).bind fun xp ↦
    (PMF.ofFintype
      (fun abe : Bool × Bool × Bool ↦
        ENNReal.ofReal (p (xor xp.1.1 xp.1.2) y (xor xp.2.1 xp.2.2) abe.1 abe.2.1 abe.2.2))
      (boxOutcome_sum_eq_one p hp (xor xp.1.1 xp.1.2) y (xor xp.2.1 xp.2.2))).bind fun abe ↦
      (binarySymmetricChannel ε₁ hε₁0 hε₁1 (xor abe.1 xp.1.1)).bind fun m'1 ↦
        (binarySymmetricChannel ε₂ hε₂0 hε₂1 (xor abe.2.2 xp.2.1)).map fun m'2 ↦
          (xp.1, xp.2, abe, (m'1, m'2))

/-- Congruence of `tripartiteRACPMF` under equal correlation tables. -/
lemma tripartiteRACPMF_congr_corr {p q : TripartiteCorrelation} (hpq : p = q)
    (hp : IsTripartiteCorr p) (hq : IsTripartiteCorr q)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 =
      tripartiteRACPMF q hq y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 := by subst hpq; rfl

private lemma pmf_map_eq_zero_of_ne {α β : Type*} (q : PMF α) (f : α → β)
    (y : β) (hne : ∀ a, y ≠ f a) : q.map f y = 0 := by
  classical
  rw [PMF.map_apply, show (fun a ↦ if y = f a then q a else 0) = fun _ ↦ 0 from
    funext fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hne a), tsum_zero]

private lemma pmf_bind_eq_zero_of_eq_zero {α β : Type*} (q : PMF α) (f : α → PMF β) (z : β)
    (h : ∀ a, f a z = 0) : (q.bind f) z = 0 := by rw [PMF.bind_apply]; simp [h]

/-- Exact product probability mass evaluation of `tripartiteRACPMF`. -/
theorem tripartiteRACPMF_apply (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (s : ProtocolSample3) :
    tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 s =
      (16 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (p (xor (pX10 s) (pX11 s)) y (xor (pX20 s) (pX21 s))
          (pA s) (pB s) (pE s)) *
        binarySymmetricChannel ε₁ hε₁0 hε₁1 (xor (pA s) (pX10 s)) (pM'1 s) *
        binarySymmetricChannel ε₂ hε₂0 hε₂1 (xor (pE s) (pX20 s)) (pM'2 s) := by
  classical
  rcases s with ⟨⟨x10, x11⟩, ⟨x20, x21⟩, ⟨a, b, e⟩, ⟨m'1, m'2⟩⟩
  rw [tripartiteRACPMF, PMF.bind_apply, tsum_eq_single ((x10, x11), (x20, x21)) ?_]
  · rw [PMF.uniformFintype_apply, show Fintype.card ((Bool × Bool) × (Bool × Bool)) = 16 by decide,
      Nat.cast_ofNat, PMF.bind_apply, tsum_eq_single (a, b, e) ?_]
    · rw [PMF.ofFintype_apply, PMF.bind_apply, tsum_eq_single m'1 ?_]
      · rw [PMF.map_apply, tsum_eq_single m'2 ?_]
        · simp [mul_assoc]
        · intro m2 hm2
          split_ifs with h
          · exact absurd (congrArg (fun z ↦ z.2.2.2.2) h).symm hm2
          · rfl
      · exact fun m1 hm1 ↦ by
          rw [pmf_map_eq_zero_of_ne _ _ _ fun m2 h ↦
            hm1 (congrArg (fun z ↦ z.2.2.2.1) h).symm, mul_zero]
    · exact fun abe habe ↦ by
        rw [pmf_bind_eq_zero_of_eq_zero _ _ _ fun m1 ↦ pmf_map_eq_zero_of_ne _ _ _ fun m2 h ↦
          habe (congrArg (fun z ↦ z.2.2.1) h).symm, mul_zero]
  · exact fun xp hxp ↦ by
      rw [pmf_bind_eq_zero_of_eq_zero _ _ _ fun abe ↦ pmf_bind_eq_zero_of_eq_zero _ _ _ fun m1 ↦
        pmf_map_eq_zero_of_ne _ _ _ fun m2 h ↦ hxp (congrArg (fun z ↦ (z.1, z.2.1)) h).symm,
        mul_zero]

/-- Real-valued probability mass evaluation of `tripartiteRACPMF`. -/
theorem toReal_tripartiteRACPMF_apply (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (s : ProtocolSample3) :
    (tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 s).toReal =
      (1 / 16 : ℝ) *
        p (xor (pX10 s) (pX11 s)) y (xor (pX20 s) (pX21 s)) (pA s) (pB s) (pE s) *
        (if pM'1 s = xor (pA s) (pX10 s) then 1 - ε₁ else ε₁) *
        (if pM'2 s = xor (pE s) (pX20 s) then 1 - ε₂ else ε₂) := by
  have hnn := ((isTripartiteCorr_iff p).1 hp).1
  rw [tripartiteRACPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, show (16 : ℝ≥0∞).toReal = 16 by norm_num, one_div,
    ENNReal.toReal_ofReal (hnn _ _ _ _ _ _),
    toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]

private lemma pmf_map_const_eq_pure {α β : Type*} (q : PMF α) (b : β) :
    q.map (fun _ ↦ b) = PMF.pure b := by
  ext z; rw [PMF.map_apply, PMF.pure_apply]
  by_cases hz : z = b
  · subst hz; simp [q.tsum_coe]
  · simp [hz]

private lemma pmf_bind_const_eq {α β : Type*} (q : PMF α) (r : PMF β) :
    q.bind (fun _ ↦ r) = r := by
  ext z; rw [PMF.bind_apply, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-- The joint distribution of the 4 input bits `(x10, x11, x20, x21)` under `tripartiteRACPMF` is
uniform on `Bool⁴`. -/
theorem tripartiteRACPMF_map_inputs (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).map (fun s ↦ (s.1, s.2.1)) =
      PMF.uniformFintype ((Bool × Bool) × (Bool × Bool)) := by
  rw [tripartiteRACPMF, PMF.map_bind]
  have hinner : ∀ xp : (Bool × Bool) × (Bool × Bool),
      ((PMF.ofFintype
        (fun abe : Bool × Bool × Bool ↦
          ENNReal.ofReal (p (xor xp.1.1 xp.1.2) y (xor xp.2.1 xp.2.2) abe.1 abe.2.1 abe.2.2))
        (boxOutcome_sum_eq_one p hp (xor xp.1.1 xp.1.2) y (xor xp.2.1 xp.2.2))).bind fun abe ↦
        (binarySymmetricChannel ε₁ hε₁0 hε₁1 (xor abe.1 xp.1.1)).bind fun m'1 ↦
          (binarySymmetricChannel ε₂ hε₂0 hε₂1 (xor abe.2.2 xp.2.1)).map fun m'2 ↦
            (xp.1, xp.2, abe, (m'1, m'2))).map (fun s ↦ (s.1, s.2.1)) = PMF.pure xp := by
    intro xp; rw [PMF.map_bind]
    simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const_eq_pure,
      pmf_bind_const_eq]
  simp_rw [hinner, PMF.bind_pure]

private lemma ennreal_eq_of_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b := (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma toReal_pmf_map_apply {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (p : PMF Ω) (f : Ω → β) (y : β) :
    (p.map f y).toReal = ∑ s : Ω, if f s = y then (p s).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp_all [eq_comm]

private lemma uniformFintype_map_eq {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [DecidableEq β] (f : α → β)
    (hcard : ∀ b : β, (Finset.univ.filter fun a : α ↦ b = f a).card * Fintype.card β =
      Fintype.card α) :
    (PMF.uniformFintype α).map f = PMF.uniformFintype β := by
  ext b
  refine ennreal_eq_of_toReal_eq (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  rw [toReal_pmf_map_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, eq_comm (b := b)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have ha0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb0 : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ((Finset.univ.filter fun a : α ↦ b = f a).card : ℝ) * (Fintype.card β : ℝ) =
      (Fintype.card α : ℝ) := by exact_mod_cast hcard b
  field_simp [ha0, hb0]; linarith

private lemma mutualInfoBits_eq_zero_of_map_uniform_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (hU : Measurable U) (hV : Measurable V)
    (hmap : p.map (fun s ↦ (U s, V s)) = PMF.uniformFintype (α × β)) :
    mutualInfoBits U V p.toMeasure = 0 := by
  classical
  refine mutualInfoBits_eq_zero_of_indepFun hU.aemeasurable hV.aemeasurable ?_
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable]
  have hfst : p.toMeasure.map U = (PMF.uniformFintype α).toMeasure := by
    rw [PMF.toMeasure_map _ _ hU,
      show p.map U = (p.map fun s ↦ (U s, V s)).map Prod.fst by rw [PMF.map_comp]; rfl, hmap]
    exact congrArg PMF.toMeasure (uniformFintype_map_eq Prod.fst fun a ↦ by
      rw [show Finset.univ.filter (fun z : α × β ↦ a = z.1) = {a} ×ˢ Finset.univ by
        ext ⟨x, y⟩; simp [eq_comm], Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_univ, Fintype.card_prod, mul_comm])
  have hsnd : p.toMeasure.map V = (PMF.uniformFintype β).toMeasure := by
    rw [PMF.toMeasure_map _ _ hV,
      show p.map V = (p.map fun s ↦ (U s, V s)).map Prod.snd by rw [PMF.map_comp]; rfl, hmap]
    exact congrArg PMF.toMeasure (uniformFintype_map_eq Prod.snd fun b ↦ by
      rw [show Finset.univ.filter (fun z : α × β ↦ b = z.2) = Finset.univ ×ˢ {b} by
        ext ⟨x, y⟩; simp [eq_comm], Finset.card_product, Finset.card_singleton, mul_one,
        Finset.card_univ, Fintype.card_prod])
  rw [PMF.toMeasure_map _ _ (hU.prodMk hV), hmap, hfst, hsnd]
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

/-- Every single input bit `pX k j` is uniformly distributed on `Bool` under `tripartiteRACPMF`. -/
theorem tripartiteRACPMF_map_pX (p : TripartiteCorrelation) (hp : IsTripartiteCorr p)
    (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (k j : Fin 2) :
    (tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).map (pX k j) =
      PMF.uniformFintype Bool := by
  let proj : (Bool × Bool) × (Bool × Bool) → Bool := fun xp ↦
    match k, j with | 0, 0 => xp.1.1 | 0, 1 => xp.1.2 | 1, 0 => xp.2.1 | 1, 1 => xp.2.2
  have hcomp : pX k j = proj ∘ fun s ↦ (s.1, s.2.1) := by
    funext s; fin_cases k <;> fin_cases j <;> rfl
  rw [hcomp, ← PMF.map_comp, tripartiteRACPMF_map_inputs]
  exact uniformFintype_map_eq proj fun b ↦ by fin_cases k <;> fin_cases j <;> cases b <;> decide

/-- Marginal Shannon entropy $H_2(X_j^k) = 1$ under any `tripartiteRACPMF`. -/
theorem shannonEntropyBits_pX_tripartiteRACPMF (p : TripartiteCorrelation)
    (hp : IsTripartiteCorr p) (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (k j : Fin 2) :
    shannonEntropyBits (pX k j)
      (tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure = 1 := by
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete, tripartiteRACPMF_map_pX,
    shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
    Fintype.card_bool, Nat.cast_ofNat, div_self log_two_pos_prot.ne']

/-- Independence of each sender's two input bits $X_1^k \perp X_0^k$, giving
$I_2(X_1^k : X_0^k) = 0$ on the right-hand side of Eq. (8)/(11). -/
theorem mutualInfoBits_pX_one_zero_tripartiteRACPMF (p : TripartiteCorrelation)
    (hp : IsTripartiteCorr p) (y : Bool) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (k : Fin 2) :
    mutualInfoBits (pX k 1) (pX k 0)
      (tripartiteRACPMF p hp y ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure = 0 := by
  refine mutualInfoBits_eq_zero_of_map_uniform_prod _ _ _ Measurable.of_discrete
    Measurable.of_discrete ?_
  let proj2 : (Bool × Bool) × (Bool × Bool) → Bool × Bool := fun xp ↦
    if k = 0 then (xp.1.2, xp.1.1) else (xp.2.2, xp.2.1)
  have hcomp : (fun s ↦ (pX k 1 s, pX k 0 s)) = proj2 ∘ fun s ↦ (s.1, s.2.1) := by
    funext s; fin_cases k <;> rfl
  rw [hcomp, ← PMF.map_comp, tripartiteRACPMF_map_inputs]
  exact uniformFintype_map_eq proj2 fun ⟨b1, b0⟩ ↦ by
    fin_cases k <;> cases b1 <;> cases b0 <;> decide

end TripartiteRACProtocol

/-! ### Conditional entropy helpers and GHZ-PR3 violation (`eq:tripartite_IC`) -/

section ConditionalEntropyHelpers

private lemma condEntropyBits_eq_zero_of_support {Ω α β : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (g : β → α)
    (hg : ∀ s ∈ p.support, U s = g (V s)) :
    condEntropyBits U V p.toMeasure = 0 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [condEntropyBits_def,
    (condEntropyRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr ?_, zero_div]
  intro y _
  refine ⟨g y, ?_⟩
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : p s = 0
  · simp [hs]
  · have hU : U s = g (V s) := hg s ((p.mem_support_iff s).mpr hs)
    by_cases hV : y = V s <;> [subst hV; skip] <;> simp [Prod.ext_iff, *]

private lemma condEntropyRVReal_xor_left_cancel {Ω Y : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Ω) (U : Ω → Bool) (V : Ω → Y) (h : Y → Bool) :
    condEntropyRVReal (fun ω ↦ xor (U ω) (h (V ω))) V P = condEntropyRVReal U V P := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def,
    show (P.map fun ω ↦ (xor (U ω) (h (V ω)), V ω)).snd = (P.map fun ω ↦ (U ω, V ω)).snd by
      rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable,
        Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let σ : Bool ≃ Bool :=
    { toFun := fun x ↦ xor x (h y), invFun := fun x ↦ xor x (h y),
      left_inv := fun x ↦ by cases x <;> cases h y <;> rfl,
      right_inv := fun x ↦ by cases x <;> cases h y <;> rfl }
  have hsing : ∀ x : Bool,
      (P.map fun ω ↦ (xor (U ω) (h (V ω)), V ω)).real {(x, y)} =
      (P.map fun ω ↦ (U ω, V ω)).real {(σ x, y)} := fun x ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, σ, Equiv.coe_fn_mk]
    constructor <;> rintro ⟨hx, hy⟩ <;> subst hy <;> refine ⟨?_, rfl⟩
    · rw [← hx]; cases U ω <;> cases h (V ω) <;> rfl
    · rw [hx]; cases x <;> cases h (V ω) <;> rfl
  simp_rw [hsing]
  exact σ.sum_comp fun x ↦ (P.map fun ω ↦ (U ω, V ω)).real {(x, y)} *
    Real.log ((P.map fun ω ↦ (U ω, V ω)).snd.real {y} / (P.map fun ω ↦ (U ω, V ω)).real {(x, y)})

end ConditionalEntropyHelpers

section GHZViolation

/-- Almost-sure correctness of Bob's guess $G_j = X_j^0 \oplus X_j^1$ on `ghzPR3` with
noiseless channels ($\varepsilon_1 = \varepsilon_2 = 0$). -/
theorem ghzPR3_protocol_guess_ae (j : Fin 2) (s : ProtocolSample3)
    (hs : s ∈ (tripartiteRACPMF ghzPR3 isTripartiteCorr_ghzPR3 (roundInput j) 0 0
      le_rfl zero_le_one le_rfl zero_le_one).support) :
    pGuess s = xor (pX 0 j s) (pX 1 j s) := by
  rw [PMF.mem_support_iff, tripartiteRACPMF_apply] at hs
  have hne_box : ENNReal.ofReal (ghzPR3 (xor (pX10 s) (pX11 s)) (roundInput j)
      (xor (pX20 s) (pX21 s)) (pA s) (pB s) (pE s)) ≠ 0 :=
    fun h0 ↦ hs (by rw [h0, mul_zero, zero_mul, zero_mul])
  have hne_m1 : binarySymmetricChannel 0 le_rfl zero_le_one (xor (pA s) (pX10 s)) (pM'1 s) ≠ 0 :=
    fun h0 ↦ hs (by rw [h0, mul_zero, zero_mul])
  have hne_m2 : binarySymmetricChannel 0 le_rfl zero_le_one (xor (pE s) (pX20 s)) (pM'2 s) ≠ 0 :=
    fun h0 ↦ hs (by rw [h0, mul_zero])
  have hbox : xor (xor (pA s) (pB s)) (pE s) =
      xor (xor (pX10 s) (pX11 s) && roundInput j) (xor (pX20 s) (pX21 s) && roundInput j) := by
    rw [ghzPR3_apply] at hne_box; by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hne_box; exact hne_box ENNReal.ofReal_zero
  have hm1 : pM'1 s = xor (pA s) (pX10 s) := by
    rw [binarySymmetricChannel_apply] at hne_m1; by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hne_m1; exact hne_m1 ENNReal.ofReal_zero
  have hm2 : pM'2 s = xor (pE s) (pX20 s) := by
    rw [binarySymmetricChannel_apply] at hne_m2; by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hne_m2; exact hne_m2 ENNReal.ofReal_zero
  rw [pGuess_apply, hm1, hm2]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · simp only [roundInput_zero, pX_zero_zero, pX_one_zero] at hbox ⊢
    generalize pA s = a at hbox ⊢; generalize pB s = b at hbox ⊢; generalize pE s = e at hbox ⊢
    generalize pX10 s = x10 at hbox ⊢; generalize pX11 s = x11 at hbox ⊢
    generalize pX20 s = x20 at hbox ⊢; generalize pX21 s = x21 at hbox ⊢
    revert a b e x10 x11 x20 x21 hbox; decide
  · simp only [roundInput_one, pX_zero_one, pX_one_one] at hbox ⊢
    generalize pA s = a at hbox ⊢; generalize pB s = b at hbox ⊢; generalize pE s = e at hbox ⊢
    generalize pX10 s = x10 at hbox ⊢; generalize pX11 s = x11 at hbox ⊢
    generalize pX20 s = x20 at hbox ⊢; generalize pX21 s = x21 at hbox ⊢
    revert a b e x10 x11 x20 x21 hbox; decide

/-- Every mutual information term $I_2(X_j^k : X_j^{1-k}, M'_1, M'_2, G_j)$ equals $1$ on
`ghzPR3` with noiseless channels ($\varepsilon_1 = \varepsilon_2 = 0$). -/
theorem ghzPR3_protocol_mi (k j : Fin 2) :
    mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF ghzPR3 isTripartiteCorr_ghzPR3 (roundInput j) 0 0
        le_rfl zero_le_one le_rfl zero_le_one).toMeasure = 1 := by
  set P_pmf := tripartiteRACPMF ghzPR3 isTripartiteCorr_ghzPR3 (roundInput j) 0 0
    le_rfl zero_le_one le_rfl zero_le_one
  rw [mutualInfoBits_eq_sub_cond Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, shannonEntropyBits_pX_tripartiteRACPMF]
  have hcond : condEntropyBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
      P_pmf.toMeasure = 0 := by
    refine condEntropyBits_eq_zero_of_support P_pmf _ _ (fun v ↦ xor v.1 v.2.2.2) fun s hs ↦ ?_
    have hg := ghzPR3_protocol_guess_ae j s hs
    fin_cases k
    · change pX 0 j s = xor (pX 1 j s) (pGuess s)
      rw [hg]; cases pX 0 j s <;> cases pX 1 j s <;> rfl
    · change pX 1 j s = xor (pX 0 j s) (pGuess s)
      rw [hg]; cases pX 0 j s <;> cases pX 1 j s <;> rfl
  rw [hcond, sub_zero]

/-- `ghzPR3` violates the per-sender multipartite $\mathcal{IC}$ bound for every sender $k$:
$1 + 1 = 2 > 1 = C_k$. -/
theorem ghzPR3_violates_tripartiteIC_perSender (k : Fin 2) :
    ∑ j : Fin 2, mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF ghzPR3 isTripartiteCorr_ghzPR3 (roundInput j) 0 0
        le_rfl zero_le_one le_rfl zero_le_one).toMeasure >
      infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  simp only [Fin.sum_univ_two, ghzPR3_protocol_mi, infoCapacity_bsc_zero]; norm_num

/-- `ghzPR3` violates the summed tripartite $\mathcal{IC}$ inequality (Eq. (8)/(11)):
$1 + 1 + 1 + 1 = 4 > 2 = C_1 + C_2$. -/
theorem ghzPR3_violates_tripartiteIC :
    ∑ k : Fin 2, ∑ j : Fin 2,
      mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
        (tripartiteRACPMF ghzPR3 isTripartiteCorr_ghzPR3 (roundInput j) 0 0
          le_rfl zero_le_one le_rfl zero_le_one).toMeasure >
      infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) +
        infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  simp only [Fin.sum_univ_two, ghzPR3_protocol_mi, infoCapacity_bsc_zero]; norm_num

end GHZViolation

/-! ### Exact 5-bit law and closed-form mutual information on `slice3D` -/

section Slice3DExactLaw

/-- Sign character $(-1)^b \in \{+1, -1\}$ of a boolean `b` (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def boolSign (b : Bool) : ℝ := if b then -1 else 1

/-- Definitional unfolding of `boolSign`. -/
lemma boolSign_def (b : Bool) : boolSign b = if b then -1 else 1 := rfl
@[simp] lemma boolSign_false : boolSign false = 1 := rfl
@[simp] lemma boolSign_true : boolSign true = -1 := rfl
lemma boolSign_xor (u v : Bool) : boolSign (xor u v) = boolSign u * boolSign v := by
  cases u <;> cases v <;> norm_num
lemma boolSign_sq (u : Bool) : boolSign u ^ 2 = 1 := by cases u <;> norm_num

private lemma bsc_prob_eq_boolSign (ε : ℝ) (u v : Bool) :
    (if u = v then 1 - ε else ε) = (1 + (1 - 2 * ε) * boolSign (xor u v)) / 2 := by
  cases u <;> cases v <;> simp [boolSign_def] <;> ring

private lemma delta_quarter_eq_boolSign (u v : Bool) :
    (if u = v then (1 / 4 : ℝ) else 0) = (1 + boolSign (xor u v)) / 8 := by
  cases u <;> cases v <;> simp [boolSign_def] <;> norm_num

private lemma extraBox3_eq_boolSign (x _y z a _b e : Bool) :
    extraBox3 x _y z a _b e = (1 + boolSign (xor a e) * (1 + boolSign (xor x z)) / 2) / 8 := by
  rw [extraBox3_apply]; cases x <;> cases z <;> cases a <;> cases e <;>
    simp [boolSign_def] <;> norm_num

private lemma slice3D_eq_boolSign (α γ lam : ℝ) (x y z a b e : Bool) :
    slice3D α γ lam x y z a b e =
      (1 + α * boolSign (xor (xor a b) (x && y)) + γ * boolSign (xor (xor e b) (z && y)) +
        lam * boolSign (xor a e) * (1 + boolSign (xor x z)) / 2) / 8 := by
  rw [slice3D_apply, delta_quarter_eq_boolSign, delta_quarter_eq_boolSign, extraBox3_eq_boolSign]
  ring

private def sampleEquiv0 :
    ProtocolSample3 ≃ (Bool × Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) where
  toFun s := ((pX10 s, pX20 s, pM'1 s, pM'2 s, pGuess s), (pX11 s, pX21 s, pA s, pE s))
  invFun u := ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1),
    (u.2.2.2.1, xor (xor u.1.2.2.1 u.1.2.2.2.1) u.1.2.2.2.2, u.2.2.2.2),
    (u.1.2.2.1, u.1.2.2.2.1))
  left_inv s := by
    rcases s with ⟨⟨x10, x11⟩, ⟨x20, x21⟩, ⟨a, b, e⟩, ⟨m1, m2⟩⟩
    cases m1 <;> cases m2 <;> cases b <;> rfl
  right_inv u := by
    rcases u with ⟨⟨x10, x20, m1, m2, g⟩, ⟨x11, x21, a, e⟩⟩
    cases m1 <;> cases m2 <;> cases g <;> rfl

private def sampleEquiv1 :
    ProtocolSample3 ≃ (Bool × Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) where
  toFun s := ((pX11 s, pX21 s, pM'1 s, pM'2 s, pGuess s), (pX10 s, pX20 s, pA s, pE s))
  invFun u := ((u.2.1, u.1.1), (u.2.2.1, u.1.2.1),
    (u.2.2.2.1, xor (xor u.1.2.2.1 u.1.2.2.2.1) u.1.2.2.2.2, u.2.2.2.2),
    (u.1.2.2.1, u.1.2.2.2.1))
  left_inv s := by
    rcases s with ⟨⟨x10, x11⟩, ⟨x20, x21⟩, ⟨a, b, e⟩, ⟨m1, m2⟩⟩
    cases m1 <;> cases m2 <;> cases b <;> rfl
  right_inv u := by
    rcases u with ⟨⟨x11, x21, m1, m2, g⟩, ⟨x10, x20, a, e⟩⟩
    cases m1 <;> cases m2 <;> cases g <;> rfl

private lemma sum_fiveBit_collapse {α β : Type*} [Finite α] [Fintype β] [DecidableEq α]
    (e : ProtocolSample3 ≃ α × β) (f : ProtocolSample3 → ℝ) (t : α) :
    (∑ s : ProtocolSample3, if (e s).1 = t then f s else 0) =
      ∑ u : β, f (e.symm (t, u)) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : α, (∑ u : β, if a = t then f (e.symm (a, u)) else 0) =
      if a = t then ∑ u : β, f (e.symm (a, u)) else 0 := fun a ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact 5-bit projected probability mass formula on `slice3D α γ lam` for BOTH rounds
$j = 0$ (`y = false`) and $j = 1$ (`y = true`):
$$p(x_1, x_2, m'_1, m'_2, g) =
  \frac{1}{32}\Bigl(1 + s_1 c_1 \alpha + s_2 c_2 \gamma
    + s_1 s_2 c_1 c_2 \frac{\lambda}{2}\Bigr),$$
where $c_k = 1 - 2\varepsilon_k$, $s_1 = (-1)^{x_1 \oplus m'_2 \oplus g}$, and
$s_2 = (-1)^{x_2 \oplus m'_1 \oplus g}$. -/
theorem slice3D_protocol_fiveBit_law {α γ lam ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hl : 0 ≤ lam) (hsum : α + γ + lam ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (j : Fin 2) (x₁ x₂ m'₁ m'₂ g : Bool) :
    (((tripartiteRACPMF (slice3D α γ lam)
        (isTripartiteCorr_slice3D hα hγ hl hsum) (roundInput j)
        ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).map
      (fun s ↦ (pX 0 j s, pX 1 j s, pM'1 s, pM'2 s, pGuess s)))
      (x₁, x₂, m'₁, m'₂, g)).toReal =
      (1 + boolSign (xor x₁ (xor m'₂ g)) * (1 - 2 * ε₁) * α +
        boolSign (xor x₂ (xor m'₁ g)) * (1 - 2 * ε₂) * γ +
        boolSign (xor x₁ (xor m'₂ g)) * boolSign (xor x₂ (xor m'₁ g)) *
          (1 - 2 * ε₁) * (1 - 2 * ε₂) * (lam / 2)) / 32 := by
  set hp := isTripartiteCorr_slice3D hα hγ hl hsum
  set P := tripartiteRACPMF (slice3D α γ lam) hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  rw [toReal_pmf_map_apply]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · rw [show (∑ s : ProtocolSample3,
        if (pX 0 0 s, pX 1 0 s, pM'1 s, pM'2 s, pGuess s) = (x₁, x₂, m'₁, m'₂, g)
        then (P s).toReal else 0) = _ from
        sum_fiveBit_collapse sampleEquiv0 (fun s ↦ (P s).toReal) (x₁, x₂, m'₁, m'₂, g)]
    dsimp only [P]
    simp_rw [toReal_tripartiteRACPMF_apply, slice3D_eq_boolSign, bsc_prob_eq_boolSign]
    simp only [sampleEquiv0, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, pX10_apply, pX11_apply,
      pX20_apply, pX21_apply, pA_apply, pB_apply, pE_apply, pM'1_apply, pM'2_apply,
      roundInput_zero, Bool.and_false, Fintype.sum_bool, boolSign_xor, boolSign_false,
      boolSign_true]
    ring_nf; simp [boolSign_sq]
  · rw [show (∑ s : ProtocolSample3,
        if (pX 0 1 s, pX 1 1 s, pM'1 s, pM'2 s, pGuess s) = (x₁, x₂, m'₁, m'₂, g)
        then (P s).toReal else 0) = _ from
        sum_fiveBit_collapse sampleEquiv1 (fun s ↦ (P s).toReal) (x₁, x₂, m'₁, m'₂, g)]
    dsimp only [P]
    simp_rw [toReal_tripartiteRACPMF_apply, slice3D_eq_boolSign, bsc_prob_eq_boolSign]
    simp only [sampleEquiv1, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, pX10_apply, pX11_apply,
      pX20_apply, pX21_apply, pA_apply, pB_apply, pE_apply, pM'1_apply, pM'2_apply,
      roundInput_one, Bool.and_true, Fintype.sum_bool, boolSign_xor, boolSign_false,
      boolSign_true]
    ring_nf; simp [boolSign_sq]

private lemma binary_condEntropy_term {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) - (u * Real.log ((u + v) / u) + v * Real.log ((u + v) / v)) / Real.log 2 =
      weightedPhi (u + v) (u - v) := by
  by_cases hw : u + v = 0
  · simp [le_antisymm (by linarith) hu, le_antisymm (by linarith) hv]
  · rw [weightedPhi_of_ne_zero hw, phiInfo_def, bitEntropy_def, Real.qaryEntropyBase_def,
      Nat.cast_ofNat, Real.qaryEntropy_two,
      show (1 + (u - v) / (u + v)) / 2 = u / (u + v) by field_simp [hw]; ring]
    have hlog : ∀ x : ℝ, (u + v) * (-(x / (u + v) * Real.log (x / (u + v)))) =
        x * Real.log ((u + v) / x) := fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · rw [show Real.log (x / (u + v)) = -Real.log ((u + v) / x) by
          rw [← Real.log_inv, inv_div]]; field_simp [hw]
    have hbin : (u + v) * Real.binEntropy (u / (u + v)) =
        u * Real.log ((u + v) / u) + v * Real.log ((u + v) / v) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show 1 - u / (u + v) = v / (u + v) by field_simp [hw]; ring]
      simp only [Real.negMulLog_def]
      rw [show -(u / (u + v)) * Real.log (u / (u + v)) =
          -((u / (u + v)) * Real.log (u / (u + v))) by ring,
        show -(v / (u + v)) * Real.log (v / (u + v)) =
          -((v / (u + v)) * Real.log (v / (u + v))) by ring, mul_add, hlog u, hlog v]
    have hlog2 : Real.log 2 ≠ 0 := log_two_pos_prot.ne'
    field_simp [hlog2]; linarith [hbin]

private lemma five_bit_condEntropyBits {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (B₁ B₂ : Ω → Bool)
    (R : Ω → Bool × Bool × Bool) (A B C : ℝ)
    (hp : ∀ b₁ b₂ r, ((p.map fun s ↦ (B₁ s, B₂ s, R s)) (b₁, b₂, r)).toReal =
      (1 + boolSign b₁ * A + boolSign b₂ * B + boolSign b₁ * boolSign b₂ * C) / 32) :
    1 - condEntropyBits B₁ (fun s ↦ (B₂ s, R s)) p.toMeasure =
      (weightedPhi (1 + B) (A + C) + weightedPhi (1 - B) (A - C)) / 2 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  set ρ := p.toMeasure.map (fun s ↦ (B₁ s, (B₂ s, R s)))
  have hsing : ∀ b₁ b₂ r, ρ.real {(b₁, (b₂, r))} =
      (1 + boolSign b₁ * A + boolSign b₂ * B + boolSign b₁ * boolSign b₂ * C) / 32 := by
    intro b₁ b₂ r
    rw [Measure.real, show ρ = (p.map fun s ↦ (B₁ s, (B₂ s, R s))).toMeasure from
        PMF.toMeasure_map _ _ Measurable.of_discrete,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← hp b₁ b₂ r, toReal_pmf_map_apply]
  have hsnd : ∀ b₂ r, ρ.snd.real {(b₂, r)} = (1 + boolSign b₂ * B) / 16 := by
    intro b₂ r
    have hm : ρ.snd = (p.map fun s ↦ (B₂ s, R s)).toMeasure := by
      rw [show ρ = p.toMeasure.map (fun s ↦ (B₁ s, (B₂ s, R s))) from rfl,
        Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable, PMF.toMeasure_map _ _ Measurable.of_discrete]
    rw [hm, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_pmf_map_apply]
    have hsum_b : (∑ s : Ω, if (B₂ s, R s) = (b₂, r) then (p s).toReal else 0) =
        ∑ b₁ : Bool, ((p.map fun s ↦ (B₁ s, B₂ s, R s)) (b₁, b₂, r)).toReal := by
      simp_rw [toReal_pmf_map_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      cases B₁ s <;> cases b₂ <;> cases B₂ s <;> simp [Prod.ext_iff]
    rw [hsum_b]; simp_rw [hp, Fintype.sum_bool, boolSign_false, boolSign_true]; ring
  have hsum1 : ∑ y : Bool × (Bool × Bool × Bool), ρ.snd.real {y} = 1 := by
    simp_rw [Fintype.sum_prod_type, hsnd, Fintype.sum_bool, boolSign_false, boolSign_true]
    simp; ring
  rw [condEntropyBits_def, condEntropyRVReal_def]
  change 1 - condEntropyReal ρ / Real.log 2 = _
  rw [condEntropyReal_def]
  conv_lhs => rw [← hsum1]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hinner : ∀ (b₂ : Bool) (r : Bool × Bool × Bool),
      ρ.snd.real {(b₂, r)} -
        (∑ b₁ : Bool, ρ.real {(b₁, (b₂, r))} *
          Real.log (ρ.snd.real {(b₂, r)} / ρ.real {(b₁, (b₂, r))})) / Real.log 2 =
      (1 / 16 : ℝ) * weightedPhi (1 + boolSign b₂ * B) (A + boolSign b₂ * C) := by
    intro b₂ r
    set u := ρ.real {(false, (b₂, r))}
    set v := ρ.real {(true, (b₂, r))}
    have hu_val : u = (1 + A + boolSign b₂ * B + boolSign b₂ * C) / 32 := by
      simp only [u, hsing, boolSign_false]; ring
    have hv_val : v = (1 - A + boolSign b₂ * B - boolSign b₂ * C) / 32 := by
      simp only [v, hsing, boolSign_true]; ring
    have huv_add : u + v = ρ.snd.real {(b₂, r)} := by rw [hsnd, hu_val, hv_val]; ring
    have huv_sub : u - v = (A + boolSign b₂ * C) / 16 := by rw [hu_val, hv_val]; ring
    rw [Fintype.sum_bool, add_comm (ρ.real {(true, (b₂, r))} * _), ← huv_add]
    change (u + v) - (u * Real.log ((u + v) / u) + v * Real.log ((u + v) / v)) / Real.log 2 = _
    rw [binary_condEntropy_term measureReal_nonneg measureReal_nonneg, huv_add, hsnd, huv_sub,
      show (1 + boolSign b₂ * B) / 16 = (1 / 16 : ℝ) * (1 + boolSign b₂ * B) by ring,
      show (A + boolSign b₂ * C) / 16 = (1 / 16 : ℝ) * (A + boolSign b₂ * C) by ring,
      weightedPhi_mul_pos (by norm_num)]
  simp_rw [hinner]; simp [boolSign_false, boolSign_true]; ring

private lemma five_bit_mutualInfoBits {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (U V M1 M2 G : Ω → Bool) (A B C : ℝ)
    (hH : shannonEntropyBits U p.toMeasure = 1)
    (hp : ∀ x₁ x₂ m'₁ m'₂ g,
      ((p.map fun s ↦ (U s, V s, M1 s, M2 s, G s)) (x₁, x₂, m'₁, m'₂, g)).toReal =
        (1 + boolSign (xor x₁ (xor m'₂ g)) * A + boolSign (xor x₂ (xor m'₁ g)) * B +
          boolSign (xor x₁ (xor m'₂ g)) * boolSign (xor x₂ (xor m'₁ g)) * C) / 32) :
    mutualInfoBits U (fun s ↦ (V s, M1 s, M2 s, G s)) p.toMeasure =
      (weightedPhi (1 + B) (A + C) + weightedPhi (1 - B) (A - C)) / 2 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let B₁ : Ω → Bool := fun s ↦ xor (xor (U s) (M2 s)) (G s)
  let B₂ : Ω → Bool := fun s ↦ xor (xor (V s) (M1 s)) (G s)
  let R : Ω → Bool × Bool × Bool := fun s ↦ (V s, M1 s, M2 s)
  let eR : Bool × Bool × Bool × Bool ≃ᵐ Bool × (Bool × Bool × Bool) :=
    { toFun := fun v ↦ (xor (xor v.1 v.2.1) v.2.2.2, (v.1, v.2.1, v.2.2.1))
      invFun := fun w ↦ (w.2.1, w.2.2.1, w.2.2.2, xor (xor w.2.1 w.2.2.1) w.1)
      left_inv := fun ⟨x2, m1, m2, g⟩ ↦ by
        simp only [Prod.mk.injEq, true_and]; cases x2 <;> cases m1 <;> cases g <;> rfl
      right_inv := fun ⟨b2, x2, m1, m2⟩ ↦ by
        simp only [Prod.mk.injEq, and_true]; cases b2 <;> cases x2 <;> cases m1 <;> rfl
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  have hcond_eq : condEntropyBits U (fun s ↦ (V s, M1 s, M2 s, G s)) p.toMeasure =
      condEntropyBits B₁ (fun s ↦ (B₂ s, R s)) p.toMeasure := by
    rw [condEntropyBits_def, condEntropyBits_def]
    have h1 : condEntropyRVReal U (fun s ↦ (V s, M1 s, M2 s, G s)) p.toMeasure =
        condEntropyRVReal U (fun s ↦ (B₂ s, R s)) p.toMeasure := by
      change _ = condEntropyRVReal U (eR ∘ fun s ↦ (V s, M1 s, M2 s, G s)) p.toMeasure
      exact (condEntropyRVReal_comp_equiv_right eR Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).symm
    let hfun : Bool × (Bool × Bool × Bool) → Bool := fun w ↦
      xor w.2.2.2 (xor (xor w.2.1 w.2.2.1) w.1)
    have h2 : B₁ = fun s ↦ xor (U s) (hfun (B₂ s, R s)) := by
      funext s; simp only [B₁, B₂, R, hfun]
      cases U s <;> cases V s <;> cases M1 s <;> cases M2 s <;> cases G s <;> rfl
    rw [h1, h2]
    exact congrArg (· / Real.log 2)
      (condEntropyRVReal_xor_left_cancel p.toMeasure U (fun s ↦ (B₂ s, R s)) hfun).symm
  have hlaw : ∀ b₁ b₂ r, ((p.map fun s ↦ (B₁ s, B₂ s, R s)) (b₁, b₂, r)).toReal =
      (1 + boolSign b₁ * A + boolSign b₂ * B + boolSign b₁ * boolSign b₂ * C) / 32 := by
    intro b₁ b₂ ⟨x₂, m'₁, m'₂⟩
    let g := xor (xor x₂ m'₁) b₂
    let x₁ := xor (xor b₁ m'₂) g
    have heq : ((p.map fun s ↦ (B₁ s, B₂ s, R s)) (b₁, b₂, (x₂, m'₁, m'₂))).toReal =
        ((p.map fun s ↦ (U s, V s, M1 s, M2 s, G s)) (x₁, x₂, m'₁, m'₂, g)).toReal := by
      rw [toReal_pmf_map_apply, toReal_pmf_map_apply]
      have hiff : ∀ s : Ω, ((B₁ s, B₂ s, R s) = (b₁, b₂, (x₂, m'₁, m'₂))) ↔
          ((U s, V s, M1 s, M2 s, G s) = (x₁, x₂, m'₁, m'₂, g)) := fun s ↦ by
        simp only [B₁, B₂, R, x₁, g, Prod.ext_iff]
        cases U s <;> cases V s <;> cases M1 s <;> cases M2 s <;> cases G s <;>
          cases b₁ <;> cases b₂ <;> cases x₂ <;> cases m'₁ <;> cases m'₂ <;> decide
      simp_rw [hiff]
    rw [heq, hp x₁ x₂ m'₁ m'₂ g,
      show xor x₁ (xor m'₂ g) = b₁ by simp only [x₁]; cases b₁ <;> cases m'₂ <;> cases g <;> decide,
      show xor x₂ (xor m'₁ g) = b₂ by simp only [g]; cases x₂ <;> cases m'₁ <;> cases b₂ <;> decide]
  rw [mutualInfoBits_eq_sub_cond Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hH, hcond_eq,
    five_bit_condEntropyBits p B₁ B₂ R A B C hlaw]

/-- **Exact closed-form mutual information for sender 0 ($\mathcal{A}$)** on `slice3D α γ lam`:
$$I_2(X_j^0 : X_j^1, M'_1, M'_2, G_j) =
  \frac{1}{2}\mathrm{weightedPhi}(1 + c_2 \gamma,\, c_1(\alpha + c_2 \lambda / 2))
  + \frac{1}{2}\mathrm{weightedPhi}(1 - c_2 \gamma,\, c_1(\alpha - c_2 \lambda / 2)).$$ -/
theorem slice3D_protocol_mi_sender0 {α γ lam ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hl : 0 ≤ lam) (hsum : α + γ + lam ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (j : Fin 2) :
    let P := (tripartiteRACPMF (slice3D α γ lam)
      (isTripartiteCorr_slice3D hα hγ hl hsum) (roundInput j)
      ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let c₁ := 1 - 2 * ε₁
    let c₂ := 1 - 2 * ε₂
    mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) P =
      (weightedPhi (1 + c₂ * γ) (c₁ * (α + c₂ * lam / 2)) +
        weightedPhi (1 - c₂ * γ) (c₁ * (α - c₂ * lam / 2))) / 2 := by
  intro P c₁ c₂
  convert five_bit_mutualInfoBits _ (pX 0 j) (pX 1 j) pM'1 pM'2 pGuess
    (c₁ * α) (c₂ * γ) (c₁ * c₂ * (lam / 2))
    (shannonEntropyBits_pX_tripartiteRACPMF _ _ _ _ _ _ _ _ _ 0 j) fun x₁ x₂ m'₁ m'₂ g ↦ ?_
    using 2 <;> [congr 1; congr 1] <;> ring
  rw [slice3D_protocol_fiveBit_law hα hγ hl hsum hε₁0 hε₁1 hε₂0 hε₂1 j x₁ x₂ m'₁ m'₂ g]; ring

/-- **Exact closed-form mutual information for sender 1 ($\mathcal{E}$)** on `slice3D α γ lam`:
$$I_2(X_j^1 : X_j^0, M'_1, M'_2, G_j) =
  \frac{1}{2}\mathrm{weightedPhi}(1 + c_1 \alpha,\, c_2(\gamma + c_1 \lambda / 2))
  + \frac{1}{2}\mathrm{weightedPhi}(1 - c_1 \alpha,\, c_2(\gamma - c_1 \lambda / 2)).$$ -/
theorem slice3D_protocol_mi_sender1 {α γ lam ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hl : 0 ≤ lam) (hsum : α + γ + lam ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (j : Fin 2) :
    let P := (tripartiteRACPMF (slice3D α γ lam)
      (isTripartiteCorr_slice3D hα hγ hl hsum) (roundInput j)
      ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let c₁ := 1 - 2 * ε₁
    let c₂ := 1 - 2 * ε₂
    mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) P =
      (weightedPhi (1 + c₁ * α) (c₂ * (γ + c₁ * lam / 2)) +
        weightedPhi (1 - c₁ * α) (c₂ * (γ - c₁ * lam / 2))) / 2 := by
  intro P c₁ c₂
  set P_pmf := tripartiteRACPMF (slice3D α γ lam)
    (isTripartiteCorr_slice3D hα hγ hl hsum) (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  let sw : Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool :=
    fun w ↦ (w.1, w.2.2.1, w.2.1, w.2.2.2)
  have hcomp1 : (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) =
      sw ∘ fun s ↦ (pX 0 j s, pM'2 s, pM'1 s, pGuess s) := rfl
  have hcomp2 : (fun s ↦ (pX 0 j s, pM'2 s, pM'1 s, pGuess s)) =
      sw ∘ fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s) := rfl
  have hsw : mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) P =
      mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'2 s, pM'1 s, pGuess s)) P :=
    le_antisymm
      (hcomp1 ▸ mutualInfoBits_comp_right (g := sw) Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete)
      (hcomp2 ▸ mutualInfoBits_comp_right (g := sw) Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete)
  rw [hsw]
  convert five_bit_mutualInfoBits P_pmf (pX 1 j) (pX 0 j) pM'2 pM'1 pGuess
    (c₂ * γ) (c₁ * α) (c₁ * c₂ * (lam / 2))
    (shannonEntropyBits_pX_tripartiteRACPMF _ _ _ _ _ _ _ _ _ 1 j) fun x₂ x₁ m'₂ m'₁ g ↦ ?_
    using 2 <;> [congr 1; congr 1] <;> ring
  have heq : ((P_pmf.map fun s ↦ (pX 1 j s, pX 0 j s, pM'2 s, pM'1 s, pGuess s))
      (x₂, x₁, m'₂, m'₁, g)).toReal =
      ((P_pmf.map fun s ↦ (pX 0 j s, pX 1 j s, pM'1 s, pM'2 s, pGuess s))
        (x₁, x₂, m'₁, m'₂, g)).toReal := by
    rw [toReal_pmf_map_apply, toReal_pmf_map_apply]
    simp_rw [Prod.ext_iff, and_comm, and_left_comm, and_assoc]
  rw [heq, slice3D_protocol_fiveBit_law hα hγ hl hsum hε₁0 hε₁1 hε₂0 hε₂1 j x₁ x₂ m'₁ m'₂ g]
  ring

/-- Specialization of `slice3D_protocol_mi_sender0` to the two-parameter slice `isotropicBox3 α γ`
($\lambda = 0$). -/
theorem isotropicBox3_protocol_mi_sender0 {α γ ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (j : Fin 2) :
    let P := (tripartiteRACPMF (isotropicBox3 α γ)
      (isTripartiteCorr_isotropicBox3 hα hγ hsum) (roundInput j)
      ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let c₁ := 1 - 2 * ε₁
    let c₂ := 1 - 2 * ε₂
    mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) P =
      (weightedPhi (1 + c₂ * γ) (c₁ * α) + weightedPhi (1 - c₂ * γ) (c₁ * α)) / 2 := by
  have h := slice3D_protocol_mi_sender0 hα hγ le_rfl (by linarith) hε₁0 hε₁1 hε₂0 hε₂1 j
  dsimp only at h ⊢
  rw [tripartiteRACPMF_congr_corr (slice3D_zero α γ)
    (isTripartiteCorr_slice3D hα hγ le_rfl (by linarith))
    (isTripartiteCorr_isotropicBox3 hα hγ hsum)
    (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1] at h
  simpa using h

/-- Specialization of `slice3D_protocol_mi_sender1` to the two-parameter slice `isotropicBox3 α γ`
($\lambda = 0$). -/
theorem isotropicBox3_protocol_mi_sender1 {α γ ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (j : Fin 2) :
    let P := (tripartiteRACPMF (isotropicBox3 α γ)
      (isTripartiteCorr_isotropicBox3 hα hγ hsum) (roundInput j)
      ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let c₁ := 1 - 2 * ε₁
    let c₂ := 1 - 2 * ε₂
    mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) P =
      (weightedPhi (1 + c₁ * α) (c₂ * γ) + weightedPhi (1 - c₁ * α) (c₂ * γ)) / 2 := by
  have h := slice3D_protocol_mi_sender1 hα hγ le_rfl (by linarith) hε₁0 hε₁1 hε₂0 hε₂1 j
  dsimp only at h ⊢
  rw [tripartiteRACPMF_congr_corr (slice3D_zero α γ)
    (isTripartiteCorr_slice3D hα hγ le_rfl (by linarith))
    (isTripartiteCorr_isotropicBox3 hα hγ hsum)
    (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1] at h
  simpa using h

end Slice3DExactLaw

/-! ### Comparison with earlier `[multiIC]` formulation without `M'` (`ap1:seven`, L518) -/

section ComparisonWithoutMPrime

/-- Marginal distribution of `(X_j^0, X_j^1, G_j)` (omitting `M'₁, M'₂`) on `isotropicBox3 α γ` is
uniform on `Bool × Bool × Bool` for all parameters `α, γ, ε₁, ε₂`. -/
theorem isotropicBox3_protocol_threeBit_law {α γ ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (j : Fin 2) :
    (tripartiteRACPMF (isotropicBox3 α γ) (isTripartiteCorr_isotropicBox3 hα hγ hsum)
      (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).map (fun s ↦ (pX 0 j s, pX 1 j s, pGuess s)) =
      PMF.uniformFintype (Bool × Bool × Bool) := by
  set P_iso := tripartiteRACPMF (isotropicBox3 α γ)
    (isTripartiteCorr_isotropicBox3 hα hγ hsum) (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  set P_sl := tripartiteRACPMF (slice3D α γ 0)
    (isTripartiteCorr_slice3D hα hγ le_rfl (by linarith)) (roundInput j)
    ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  have hpmf_eq : P_iso = P_sl :=
    tripartiteRACPMF_congr_corr (slice3D_zero α γ).symm _ _ _ _ _ _ _ _ _
  ext ⟨x₁, x₂, g⟩
  rw [PMF.uniformFintype_apply, show Fintype.card (Bool × Bool × Bool) = 8 by decide]
  refine ennreal_eq_of_toReal_eq (PMF.apply_ne_top _ _) (by simp) ?_
  have hmap_sum : (P_iso.map (fun s ↦ (pX 0 j s, pX 1 j s, pGuess s)) (x₁, x₂, g)).toReal =
      ∑ m'₁ : Bool, ∑ m'₂ : Bool,
        ((P_sl.map (fun s ↦ (pX 0 j s, pX 1 j s, pM'1 s, pM'2 s, pGuess s)))
          (x₁, x₂, m'₁, m'₂, g)).toReal := by
    rw [hpmf_eq, toReal_pmf_map_apply]
    simp_rw [toReal_pmf_map_apply]
    have hswap : (∑ m'₁ : Bool, ∑ m'₂ : Bool, ∑ s : ProtocolSample3,
        if (pX 0 j s, pX 1 j s, pM'1 s, pM'2 s, pGuess s) = (x₁, x₂, m'₁, m'₂, g)
        then (P_sl s).toReal else 0) =
        ∑ s : ProtocolSample3, ∑ m'₁ : Bool, ∑ m'₂ : Bool,
        if (pX 0 j s, pX 1 j s, pM'1 s, pM'2 s, pGuess s) = (x₁, x₂, m'₁, m'₂, g)
        then (P_sl s).toReal else 0 := by
      conv_lhs => arg 2; ext m'₁; rw [Finset.sum_comm]
      exact Finset.sum_comm
    conv_rhs => rw [hswap]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    generalize (P_sl s).toReal = c
    simp only [Prod.mk.injEq, Fintype.sum_bool]
    by_cases hx1 : pX 0 j s = x₁
    · by_cases hx2 : pX 1 j s = x₂
      · by_cases hg : pGuess s = g
        · rw [hg]; cases pM'1 s <;> cases pM'2 s <;> simp [hx1, hx2]
        · cases pM'1 s <;> cases pM'2 s <;> simp [hx1, hx2, pGuess_apply] at hg ⊢
      · simp [hx2]
    · simp [hx1]
  rw [hmap_sum]; dsimp only [P_sl]
  simp_rw [slice3D_protocol_fiveBit_law hα hγ le_rfl (by linarith)
    hε₁0 hε₁1 hε₂0 hε₂1 j x₁ x₂ _ _ g]
  simp only [Fintype.sum_bool, boolSign_xor, boolSign_false, boolSign_true]
  norm_num; ring

/-- **Invisibility of the slice without `M'`** (Supplementary Material `ap1:seven`, L518):
omitting the received message tuple $\mathbf{M'}$ makes $I_2(X_j^k : X_j^{1-k}, G_j) = 0$
identically across the entire `isotropicBox3 α γ` slice for all $k, j \in \{0, 1\}$. -/
theorem isotropicBox3_protocol_without_msg_mi_zero {α γ ε₁ ε₂ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (k j : Fin 2) :
    mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 α γ) (isTripartiteCorr_isotropicBox3 hα hγ hsum)
        (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure = 0 := by
  refine mutualInfoBits_eq_zero_of_map_uniform_prod _ _ _ Measurable.of_discrete
    Measurable.of_discrete ?_
  let ψ : Bool × Bool × Bool → Bool × (Bool × Bool) := fun t ↦
    if k = 0 then (t.1, (t.2.1, t.2.2)) else (t.2.1, (t.1, t.2.2))
  have hcomp : (fun s ↦ (pX k j s, (pX (1 - k) j s, pGuess s))) =
      ψ ∘ fun s ↦ (pX 0 j s, pX 1 j s, pGuess s) := by
    funext s; fin_cases k <;> rfl
  rw [hcomp, ← PMF.map_comp,
    isotropicBox3_protocol_threeBit_law hα hγ hsum hε₁0 hε₁1 hε₂0 hε₂1 j]
  exact uniformFintype_map_eq ψ fun ⟨u, ⟨v, g⟩⟩ ↦ by
    fin_cases k <;> cases u <;> cases v <;> cases g <;> decide

/-- On endpoint `isotropicBox3 1 0` ($\mathrm{PR}_{\mathcal{AB}} \otimes W_{\mathcal{E}}$) at
$\varepsilon_1 = \varepsilon_2 = 0$, the old `[multiIC]` criterion without $\mathbf{M'}$ vanishes
identically (`0 = 0`) for every $k, j$. -/
theorem isotropicBox3_1_0_without_msg_mi_zero (k j : Fin 2) :
    mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 1 0)
        (isTripartiteCorr_isotropicBox3 zero_le_one le_rfl (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure = 0 :=
  isotropicBox3_protocol_without_msg_mi_zero zero_le_one le_rfl (by norm_num)
    le_rfl zero_le_one le_rfl zero_le_one k j

/-- On endpoint `isotropicBox3 0 1` ($\mathrm{PR}_{\mathcal{BE}} \otimes W_{\mathcal{A}}$) at
$\varepsilon_1 = \varepsilon_2 = 0$, the old `[multiIC]` criterion without $\mathbf{M'}$ vanishes
identically (`0 = 0`) for every $k, j$. -/
theorem isotropicBox3_0_1_without_msg_mi_zero (k j : Fin 2) :
    mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 0 1)
        (isTripartiteCorr_isotropicBox3 le_rfl zero_le_one (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure = 0 :=
  isotropicBox3_protocol_without_msg_mi_zero le_rfl zero_le_one (by norm_num)
    le_rfl zero_le_one le_rfl zero_le_one k j

/-- Contrastingly, WITH `(M'₁, M'₂)` kept on `isotropicBox3 1 0` at $\varepsilon_1 = \varepsilon_2
= 0$, sender $k = 0$ ($\mathcal{A}$) attains $I_2 = 1$ in every round $j$. -/
theorem isotropicBox3_1_0_protocol_mi_sender0 (j : Fin 2) :
    mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 1 0)
        (isTripartiteCorr_isotropicBox3 zero_le_one le_rfl (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure = 1 := by
  rw [isotropicBox3_protocol_mi_sender0 zero_le_one le_rfl (by norm_num)
    le_rfl zero_le_one le_rfl zero_le_one j]; norm_num

/-- Per-sender $\mathcal{IC}$ violation for sender $k = 0$ ($\mathcal{A}$) on `isotropicBox3 1 0`
at $\varepsilon_1 = \varepsilon_2 = 0$: $1 + 1 = 2 > 1 = C_1$. -/
theorem isotropicBox3_1_0_violates_perSender0 :
    ∑ j : Fin 2, mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 1 0)
        (isTripartiteCorr_isotropicBox3 zero_le_one le_rfl (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure >
      infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  simp only [Fin.sum_univ_two, isotropicBox3_1_0_protocol_mi_sender0, infoCapacity_bsc_zero]
  norm_num

/-- Contrastingly, WITH `(M'₁, M'₂)` kept on `isotropicBox3 0 1` at $\varepsilon_1 = \varepsilon_2
= 0$, sender $k = 1$ ($\mathcal{E}$) attains $I_2 = 1$ in every round $j$. -/
theorem isotropicBox3_0_1_protocol_mi_sender1 (j : Fin 2) :
    mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 0 1)
        (isTripartiteCorr_isotropicBox3 le_rfl zero_le_one (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure = 1 := by
  rw [isotropicBox3_protocol_mi_sender1 le_rfl zero_le_one (by norm_num)
    le_rfl zero_le_one le_rfl zero_le_one j]; norm_num

/-- Per-sender $\mathcal{IC}$ violation for sender $k = 1$ ($\mathcal{E}$) on `isotropicBox3 0 1`
at $\varepsilon_1 = \varepsilon_2 = 0$: $1 + 1 = 2 > 1 = C_2$. -/
theorem isotropicBox3_0_1_violates_perSender1 :
    ∑ j : Fin 2, mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF (isotropicBox3 0 1)
        (isTripartiteCorr_isotropicBox3 le_rfl zero_le_one (by norm_num))
        (roundInput j) 0 0 le_rfl zero_le_one le_rfl zero_le_one).toMeasure >
      infoCapacity (binarySymmetricChannel 0 le_rfl zero_le_one) := by
  simp only [Fin.sum_univ_two, isotropicBox3_0_1_protocol_mi_sender1, infoCapacity_bsc_zero]
  norm_num

end ComparisonWithoutMPrime

/-! ### Per-sender protocol $\mathcal{IC}$ and instantiation on local tripartite correlations -/

section PerSenderProtocolICAndLocal

/-- Per-sender tripartite information causality condition on the two-sender, two-round random
access code protocol: for each sender $k \in \{0, 1\}$ and all binary symmetric channel noise
rates $\varepsilon_1, \varepsilon_2 \in [0, 1]$, the receiver's total mutual information in bits
about sender $k$'s inputs across both rounds $j \in \{0, 1\}$ does not exceed channel $k$'s
capacity. -/
@[expose] def PerSenderProtocolIC (p : TripartiteCorrelation) (hp : IsTripartiteCorr p) :
    Prop :=
  ∀ (k : Fin 2) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1),
    ∑ j : Fin 2, mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
      (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      if k = 0 then infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1)
      else infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1)

/-- Definitional unfolding of `PerSenderProtocolIC`. -/
lemma perSenderProtocolIC_def (p : TripartiteCorrelation) (hp : IsTripartiteCorr p) :
    PerSenderProtocolIC p hp =
      ∀ (k : Fin 2) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
        (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1),
        ∑ j : Fin 2, mutualInfoBits (pX k j)
            (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
            (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
          if k = 0 then infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1)
          else infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) := rfl

/-- Characterization of `PerSenderProtocolIC`. -/
@[simp] theorem perSenderProtocolIC_iff (p : TripartiteCorrelation)
    (hp : IsTripartiteCorr p) :
    PerSenderProtocolIC p hp ↔
      ∀ (k : Fin 2) (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
        (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1),
        ∑ j : Fin 2, mutualInfoBits (pX k j)
            (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
            (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
          if k = 0 then infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1)
          else infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) := Iff.rfl

/-- Per-sender protocol information causality implies the summed two-sender inequality
$\sum_{k=0}^1 \sum_{j=0}^1 I_2(X_j^k : X_j^{1-k}, M'_1, M'_2, G_j) \le
2 - \sum_{k=1}^2 h_2(1 - \varepsilon_k)$. -/
theorem perSenderProtocolIC_implies_summed {p : TripartiteCorrelation}
    {hp : IsTripartiteCorr p} (hic : PerSenderProtocolIC p hp)
    {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ∑ k : Fin 2, ∑ j : Fin 2,
      mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s))
        (tripartiteRACPMF p hp (roundInput j) ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      2 - (bitEntropy (1 - ε₁) + bitEntropy (1 - ε₂)) := by
  have h0 := hic 0 ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  have h1 := hic 1 ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  have hc1 : infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1) = 1 - bitEntropy (1 - ε₁) := by
    rw [← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1, phiInfo_def,
      show (1 + (1 - 2 * ε₁)) / 2 = 1 - ε₁ by ring]
  have hc2 : infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) = 1 - bitEntropy (1 - ε₂) := by
    rw [← phiInfo_eq_infoCapacity_bsc hε₂0 hε₂1, phiInfo_def,
      show (1 + (1 - 2 * ε₂)) / 2 = 1 - ε₂ by ring]
  simp only [ite_true] at h0
  have hk1 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)] at h1
  rw [hc1] at h0
  rw [hc2] at h1
  rw [Fin.sum_univ_two]
  linarith

end PerSenderProtocolICAndLocal

end Papers.arxiv_2405_20115

end
