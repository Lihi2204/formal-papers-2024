module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahilo Tanaka, Yu Nakayama, "Infinitely
   many new renormalization group flows between Virasoro minimal models from non-invertible
   symmetries", arXiv:2407.21353 (v1), https://arxiv.org/abs/2407.21353. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21353.RGFlows
public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
import Mathlib.Tactic

/-!
# Half-Integer-$k$ Renormalization Group Flows and Emergent $\mathbb{Z}_2$ Symmetry

Formalizes Section 3.2 (`\label{halfk}`, `minimalmodelRGflow.tex:354-370`) of Tanaka--Nakayama
(`arXiv:2407.21353v1`): half-integer-$k$ minimal model flows
$\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$ induced by $\phi_{(1, 2k+1)}$ ($k = K/2$,
$I = J/2$ with `Odd K`), exact preservation of the odd-$r$ subring $SO(3)_{\lfloor q/2 \rfloor - 1}$
(matching `CategoryTheory.sl2AdjointSet` for odd $q$), the quantum-dimension ratio $(-1)^{r+1}$,
the defect Hilbert space spin content of $\mathcal{H}_{L_{(3,1)}}$, the $k = 1/2$ weight and
$(p, q)$-swap relation, and anomaly-flipping emergent $\mathbb{Z}_2$ symmetry for odd $q$.

## Main declarations

- `Papers.arxiv_2407_21353.halfInt_I_parity`,
  `Papers.arxiv_2407_21353.coprime_half_add_iff_sub`,
  `Papers.arxiv_2407_21353.effCentralCharge_halfInt_uv_gt_ir`.
- `Papers.arxiv_2407_21353.halfIntLambdaRange`,
  `Papers.arxiv_2407_21353.commutesWithPrimary_firstRow_firstCol_even_iff_odd`,
  `Papers.arxiv_2407_21353.fusionCoeff_firstRow_odd_closed`,
  `Papers.arxiv_2407_21353.card_odd_firstRow`,
  `Papers.arxiv_2407_21353.mem_sl2AdjointSet_iff_odd`.
- `Papers.arxiv_2407_21353.qdim_firstRow_halfInt_ratio`,
  `Papers.arxiv_2407_21353.qdim_firstRow_halfInt_invariant`.
- `Papers.arxiv_2407_21353.spinContent_firstRow_three`,
  `Papers.arxiv_2407_21353.spinContent_firstRow_three_halfInt_rg_eq`.
- `Papers.arxiv_2407_21353.z2Line_commutes_firstCol_even_iff_even_q`,
  `Papers.arxiv_2407_21353.z2Charge_firstCol_even_of_odd_q`,
  `Papers.arxiv_2407_21353.z2Line_halfInt_flips_anomaly`,
  `Papers.arxiv_2407_21353.kacWeight_half_one_two`.

## Source correspondence

- `minimalmodelRGflow.tex` (`arXiv:2407.21353v1`, §3.2):
  - Half-integer parameterization $k = K/2$, $I = J/2$: `halfInt_I_parity`,
    `coprime_half_add_iff_sub`, `effCentralCharge_halfInt_uv_gt_ir`.
  - Even-index fusion & $SO(3)_{\lfloor q/2 \rfloor - 1}$ preservation: `halfIntLambdaRange`,
    `commutesWithPrimary_firstRow_firstCol_even_iff_odd`, `fusionCoeff_firstRow_odd_closed`,
    `card_odd_firstRow`, `mem_sl2AdjointSet_iff_odd`.
  - Quantum dimension ratio $(-1)^{r+1}$: `qdim_firstRow_halfInt_ratio`,
    `qdim_firstRow_halfInt_invariant`.
  - Defect spin content of $\mathcal{H}_{L_{(3,1)}}$: `spinContent_firstRow_three`,
    `spinContent_firstRow_three_halfInt_rg_eq`.
  - $k = 1/2$ case & emergent anomaly-flipping $\mathbb{Z}_2$: `kacWeight_half_one_two`,
    `kacWeight_swap_one_two`, `z2Line_commutes_firstCol_even_iff_even_q`,
    `z2Charge_firstCol_even_of_odd_q`, `z2Line_halfInt_flips_anomaly`.

## Formalization Notes

None in this module; formalizes standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2407_21353

private lemma rawFusion_eq_one_iff {p q : ℕ} (a b c : KacIdx p q) :
    rawFusion p q a b c = 1 ↔ su2Channel q a.r b.r c.r = 1 ∧ su2Channel p a.s b.s c.s = 1 := by
  have := su2Channel_le_one q a.r b.r c.r
  have := su2Channel_le_one p a.s b.s c.s
  rw [rawFusion_def]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩

private lemma fusionCoeff_ne_zero_iff_raw {p q : ℕ} (a b c : KacIdx p q) :
    fusionCoeff (Primary.mk a) (Primary.mk b) (Primary.mk c) ≠ 0 ↔
      rawFusion p q a b c = 1 ∨ rawFusion p q a b c.flip = 1 := by
  have := rawFusion_le_one p q a b c
  have := rawFusion_le_one p q a b c.flip
  rw [fusionCoeff_mk]
  omega

/-! ### Half-Integer Parameterization ($k = K/2$, $I = J/2$) -/

private lemma halfInt_sub_par {K q J : ℕ} (hpar : (K * q + J) % 2 = 0) (_hle : J ≤ K * q) :
    (K * q - J) % 2 = 0 := by
  omega

private lemma halfInt_sum_eq {K q J : ℕ} (hpar : (K * q + J) % 2 = 0) (hle : J ≤ K * q) :
    (K * q + J) / 2 + (K * q - J) / 2 = K * q := by
  omega

/-- For $k = K / 2$ with `Odd K` and $I = J / 2$, integrality of $p_+ = (K q + J) / 2$ forces $J$
and $q$ to have the same parity: $I$ is an integer when $q$ is even and a half-integer when $q$ is
odd. -/
theorem halfInt_I_parity {K q J : ℕ} (hK : Odd K) (hpar : (K * q + J) % 2 = 0) :
    (Even J ↔ Even q) ∧ (Odd J ↔ Odd q) := by
  rcases hK with ⟨m, rfl⟩
  have hmod : (q + J) % 2 = 0 := by
    have h1 : (2 * m + 1) * q + J = 2 * (m * q) + (q + J) := by ring
    omega
  simp only [Nat.even_iff, Nat.odd_iff]
  constructor <;> omega

/-- Rational identity $p_+ = (K / 2) q + J / 2$ for the UV parameter $p_+ = (K q + J) / 2$. -/
theorem halfInt_pPlus_rat {K q J : ℕ} (hpar : (K * q + J) % 2 = 0) :
    (((K * q + J) / 2 : ℕ) : ℚ) = (K : ℚ) / 2 * q + (J : ℚ) / 2 := by
  have h2 : 2 * ((K * q + J) / 2) = K * q + J := by omega
  have hQ : 2 * (((K * q + J) / 2 : ℕ) : ℚ) = (K : ℚ) * q + J := by exact_mod_cast h2
  linarith

/-- Rational identity $p_- = (K / 2) q - J / 2$ for the IR parameter $p_- = (K q - J) / 2$. -/
theorem halfInt_pMinus_rat {K q J : ℕ} (hpar : (K * q + J) % 2 = 0) (hle : J ≤ K * q) :
    (((K * q - J) / 2 : ℕ) : ℚ) = (K : ℚ) / 2 * q - (J : ℚ) / 2 := by
  have h2 : 2 * ((K * q - J) / 2) = K * q - J := by omega
  have hQ : 2 * (((K * q - J) / 2 : ℕ) : ℚ) = ((K * q - J : ℕ) : ℚ) := by exact_mod_cast h2
  rw [Nat.cast_sub hle, Nat.cast_mul] at hQ
  linarith

/-- Coprimality with $q$ is equivalent for the UV parameter $p_+ = (K q + J) / 2$ and the IR
parameter $p_- = (K q - J) / 2$. -/
theorem coprime_half_add_iff_sub {K q J : ℕ} (_hK : Odd K) (hpar : (K * q + J) % 2 = 0)
    (hle : J ≤ K * q) :
    Nat.Coprime ((K * q + J) / 2) q ↔ Nat.Coprime ((K * q - J) / 2) q := by
  set pPlus := (K * q + J) / 2
  set pMinus := (K * q - J) / 2
  have hsum : pPlus + pMinus = K * q := halfInt_sum_eq hpar hle
  have hgcd : Nat.gcd pPlus q = Nat.gcd pMinus q := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hsub : pMinus = K * q - pPlus := by omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) K)
        (Nat.gcd_dvd_left _ _)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hsub : pPlus = K * q - pMinus := by omega
      rw [hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) K)
        (Nat.gcd_dvd_left _ _)
  simp only [Nat.coprime_iff_gcd_eq_one, hgcd]

/-- Monotonicity of the effective central charge
$c_{\mathrm{eff}}(p_-, q) < c_{\mathrm{eff}}(p_+, q)$ along a half-integer-$k$ RG flow. -/
theorem effCentralCharge_halfInt_uv_gt_ir {K q J : ℕ} (_hK : Odd K) (hJ1 : 1 ≤ J)
    (_hJq : J < 2 * q) (hpar : (K * q + J) % 2 = 0) (hq : 0 < q)
    (hsub : 1 ≤ (K * q - J) / 2) :
    effCentralCharge ((K * q - J) / 2) q < effCentralCharge ((K * q + J) / 2) q :=
  effCentralCharge_strictMono_left (by omega) hq (by omega)

/-! ### Even-Index Fusion and Exact Odd-$r$ Subring Preservation -/

/-- Fusion index range for $\phi_{(1, K+1)} \times \phi_{(\rho, \sigma)}$ in $\mathcal{M}(p, q)$
with `Odd K` (so $2k + 1 = K + 1$ is even). -/
def halfIntLambdaRange (p K σ : ℕ) : Finset ℕ :=
  (Finset.Icc (1 + Int.natAbs ((K + 1 : ℤ) - σ))
    (min (K + σ) (2 * p - 2 - K - σ))).filter (fun l ↦ (l + σ) % 2 = 1)

theorem halfIntLambdaRange_def (p K σ : ℕ) :
    halfIntLambdaRange p K σ =
      (Finset.Icc (1 + Int.natAbs ((K + 1 : ℤ) - σ))
        (min (K + σ) (2 * p - 2 - K - σ))).filter (fun l ↦ (l + σ) % 2 = 1) := by
  rfl

theorem mem_halfIntLambdaRange_iff {p K σ l : ℕ} :
    l ∈ halfIntLambdaRange p K σ ↔ 1 + Int.natAbs ((K + 1 : ℤ) - σ) ≤ l ∧
      l ≤ min (K + σ) (2 * p - 2 - K - σ) ∧ (l + σ) % 2 = 1 := by
  rw [halfIntLambdaRange_def, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem su2Channel_firstCol_even_eq_one_iff {p K σ l : ℕ} (hK : Odd K) :
    su2Channel p (K + 1) σ l = 1 ↔ l ∈ halfIntLambdaRange p K σ := by
  rcases hK with ⟨m, rfl⟩
  rw [su2Channel_eq_one_iff, mem_halfIntLambdaRange_iff]
  omega

/-- Every index $l$ appearing in $\phi_{(1, K+1)} \times \phi_{(\rho, \sigma)}$ has opposite
parity to $\sigma$, i.e., $l + \sigma$ is odd. -/
theorem halfIntLambdaRange_parity {p K σ l : ℕ} (hl : l ∈ halfIntLambdaRange p K σ) :
    (l + σ) % 2 = 1 :=
  (mem_halfIntLambdaRange_iff.mp hl).2.2

/-- Index bounds `1 ≤ l < p` for every $l \in \mathrm{halfIntLambdaRange}\,p\,K\,\sigma$. -/
theorem halfIntLambdaRange_bounds {p K σ l : ℕ} (hl : l ∈ halfIntLambdaRange p K σ) :
    1 ≤ l ∧ l < p := by
  rw [mem_halfIntLambdaRange_iff] at hl
  omega

theorem fusionCoeff_firstCol_even_mk {p q K : ℕ} (hK : Odd K) (hq : 2 ≤ q) (hKp : K + 1 < p)
    (ρ σ : ℕ) (hρ1 : 1 ≤ ρ) (hρq : ρ < q) (hσ1 : 1 ≤ σ) (hσp : σ < p) (c : Primary p q) :
    fusionCoeff (Primary.firstCol hq (K + 1) (by omega) hKp)
        (Primary.mk ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩) c ≠ 0 ↔
      ∃ (l : ℕ) (hl : l ∈ halfIntLambdaRange p K σ), c = Primary.mk ⟨ρ, l, hρ1, hρq,
        (halfIntLambdaRange_bounds hl).1, (halfIntLambdaRange_bounds hl).2⟩ := by
  induction c using Primary.ind with | h z =>
  let a : KacIdx p q := ⟨1, K + 1, le_rfl, by omega, by omega, hKp⟩
  let b : KacIdx p q := ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩
  rw [Primary.firstCol_def]
  constructor
  · intro hne
    have ext (w : KacIdx p q) (hw : rawFusion p q a b w = 1) (hzw : Primary.mk z = Primary.mk w) :
        ∃ (l : ℕ) (hl : l ∈ halfIntLambdaRange p K σ),
          Primary.mk z = Primary.mk ⟨ρ, l, hρ1, hρq, (halfIntLambdaRange_bounds hl).1,
            (halfIntLambdaRange_bounds hl).2⟩ := by
      rw [rawFusion_eq_one_iff] at hw
      have hwr : su2Channel q 1 ρ w.r = 1 := hw.1
      rw [su2Channel_one_left ρ w.r hρ1 hρq] at hwr
      exact ⟨w.s, (su2Channel_firstCol_even_eq_one_iff hK).mp hw.2,
        hzw ▸ congrArg Primary.mk (KacIdx.ext (by by_contra h; simp [h] at hwr : ρ = w.r).symm
          rfl)⟩
    rcases (fusionCoeff_ne_zero_iff_raw a b z).mp hne with hw | hw
    · exact ext z hw rfl
    · exact ext z.flip hw (Primary.mk_flip z).symm
  · rintro ⟨l, hl, hcz⟩
    let w : KacIdx p q := ⟨ρ, l, hρ1, hρq, (halfIntLambdaRange_bounds hl).1,
      (halfIntLambdaRange_bounds hl).2⟩
    exact hcz ▸ (fusionCoeff_ne_zero_iff_raw a b w).mpr (Or.inl <|
      (rawFusion_eq_one_iff a b w).mpr ⟨by
        change su2Channel q 1 ρ ρ = 1; simp [su2Channel_one_left ρ ρ hρ1 hρq],
        (su2Channel_firstCol_even_eq_one_iff hK).mpr hl⟩)

private lemma verlindeAction_firstRow_neg_of_same_r_odd_sum {p q : ℕ} (hpq : Nat.Coprime p q)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) {x y : KacIdx p q}
    (hr : x.r = y.r) (hpar : (x.s + y.s) % 2 = 1) :
    verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk x) =
      (-1 : ℝ) ^ (r - 1) * verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk y) := by
  rw [verlindeAction_firstRow_mk hpq hp hq r hr1 hrq x,
    verlindeAction_firstRow_mk hpq hp hq r hr1 hrq y, hr]
  have hpow : (-1 : ℝ) ^ ((r - 1) * x.s) = (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ ((r - 1) * y.s) := by
    rw [← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    have hx : x.s % 2 = (y.s + 1) % 2 := by omega
    rw [Nat.mul_mod, hx, ← Nat.mul_mod, mul_add, mul_one, add_comm ((r - 1) * y.s)]
  rw [hpow]
  ring

private lemma fusionCoeff_firstCol_even_extract {p q : ℕ} (hq : 2 ≤ q) (s : ℕ) (hs1 : 1 ≤ s)
    (hsp : s < p) (hs_even : Even s) (x y : KacIdx p q)
    (hne : fusionCoeff (Primary.firstCol hq s hs1 hsp) (Primary.mk x) (Primary.mk y) ≠ 0) :
    ∃ z : KacIdx p q, Primary.mk y = Primary.mk z ∧ z.r = x.r ∧ (z.s + x.s) % 2 = 1 := by
  let a : KacIdx p q := ⟨1, s, le_rfl, by omega, hs1, hsp⟩
  rw [Primary.firstCol_def] at hne
  have ex (w : KacIdx p q) (hw : rawFusion p q a x w = 1) (hyw : Primary.mk y = Primary.mk w) :
      ∃ z : KacIdx p q, Primary.mk y = Primary.mk z ∧ z.r = x.r ∧ (z.s + x.s) % 2 = 1 := by
    rw [rawFusion_eq_one_iff] at hw
    have hwr : su2Channel q 1 x.r w.r = 1 := hw.1
    rw [su2Channel_one_left x.r w.r x.hr_pos x.hr_lt] at hwr
    have hws : su2Channel p s x.s w.s = 1 := hw.2
    rw [su2Channel_eq_one_iff] at hws
    rcases hs_even with ⟨m, rfl⟩
    exact ⟨w, hyw, (by by_contra h; simp [h] at hwr : x.r = w.r).symm, by omega⟩
  rcases (fusionCoeff_ne_zero_iff_raw a x y).mp hne with hw | hw
  · exact ex y hw rfl
  · exact ex y.flip hw (Primary.mk_flip y).symm

/-- An even-column primary $\phi_{(1, s)}$ commutes with $L_{(r, 1)}$ on all primary states if
and only if $r$ is odd. -/
theorem commutesWithPrimary_firstRow_firstCol_even_iff_odd {p q : ℕ} (hpq : Nat.Coprime p q)
    (_hp : 3 ≤ p) (_hq : 3 ≤ q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) (hs_even : Even s)
    (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
    CommutesWithPrimary (by omega) (by omega)
        (Primary.firstRow (by omega) r hr1 hrq) (Primary.firstCol (by omega) s hs1 hsp) ↔
      Odd r := by
  constructor
  · intro hcomm
    rw [CommutesWithPrimary_def] at hcomm
    have hv := hcomm (Primary.vac (by omega) (by omega)) (Primary.firstCol (by omega) s hs1 hsp)
    rw [fusionCoeff_vac_right hpq (by omega) (by omega)] at hv
    simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
    rw [Primary.firstCol_def, Primary.vac_eq_mk] at hv
    have hneg := verlindeAction_firstRow_neg_of_same_r_odd_sum hpq (by omega) (by omega)
      r hr1 hrq (x := ⟨1, s, le_rfl, by omega, hs1, hsp⟩) (y := KacIdx.vac (by omega) (by omega))
      rfl (by rcases hs_even with ⟨m, rfl⟩; simp [KacIdx.vac_s]; omega)
    rw [hv, ← Primary.vac_eq_mk, verlindeAction_def, ← qdim_eq_div] at hneg
    have hq0 := qdim_firstRow_ne_zero hpq (by omega : 2 ≤ p) (by omega : 2 ≤ q) r hr1 hrq
    have hpow1 : (-1 : ℝ) ^ (r - 1) = 1 := by
      have hmul := mul_eq_right₀ hq0 |>.mp hneg.symm
      exact hmul
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨m, rfl⟩
    have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow] at hpow1
    norm_num at hpow1
  · intro hr_odd
    rw [CommutesWithPrimary_def]
    intro u v
    by_cases h0 : fusionCoeff (Primary.firstCol (by omega) s hs1 hsp) u v = 0
    · simp [h0]
    · induction u using Primary.ind with | h x =>
      induction v using Primary.ind with | h y =>
      rcases fusionCoeff_firstCol_even_extract (by omega) s hs1 hsp hs_even x y h0 with
        ⟨z, hyz, hzr, hpar⟩
      have hev : Even (r - 1) := by
        rcases hr_odd with ⟨m, rfl⟩
        exact ⟨m, by omega⟩
      have hact := verlindeAction_firstRow_neg_of_same_r_odd_sum hpq (by omega) (by omega)
        r hr1 hrq hzr hpar
      rw [hev.neg_one_pow, one_mul] at hact
      rw [hyz, hact, mul_comm]

/-- The odd-index first-row primaries $\{L_{(2\ell + 1, 1)} \mid 1 \le 2\ell + 1 < q\}$ form a
fusion-closed subring. -/
theorem fusionCoeff_firstRow_odd_closed {p q : ℕ} (hp : 2 ≤ p) (_hq : 2 ≤ q)
    (r₁ r₂ : ℕ) (hr1_odd : Odd r₁) (hr11 : 1 ≤ r₁) (hr1q : r₁ < q)
    (hr2_odd : Odd r₂) (hr21 : 1 ≤ r₂) (hr2q : r₂ < q) (c : Primary p q)
    (hne : fusionCoeff (Primary.firstRow hp r₁ hr11 hr1q)
      (Primary.firstRow hp r₂ hr21 hr2q) c ≠ 0) :
    ∃ (r₃ : ℕ) (_hr3_odd : Odd r₃) (hr31 : 1 ≤ r₃) (hr3q : r₃ < q),
      c = Primary.firstRow hp r₃ hr31 hr3q := by
  induction c using Primary.ind with | h z =>
  rw [Primary.firstRow_def, Primary.firstRow_def] at hne
  let a : KacIdx p q := ⟨r₁, 1, hr11, hr1q, le_rfl, hp⟩
  let b : KacIdx p q := ⟨r₂, 1, hr21, hr2q, le_rfl, hp⟩
  have ext_w (w : KacIdx p q) (hw : rawFusion p q a b w = 1) (hzw : Primary.mk z = Primary.mk w) :
      ∃ (r₃ : ℕ) (_hr3_odd : Odd r₃) (hr31 : 1 ≤ r₃) (hr3q : r₃ < q),
        Primary.mk z = Primary.mk ⟨r₃, 1, hr31, hr3q, le_rfl, hp⟩ := by
    rw [rawFusion_eq_one_iff] at hw
    have hws : su2Channel p 1 1 w.s = 1 := hw.2
    rw [su2Channel_one_left 1 w.s le_rfl hp] at hws
    have hwr : su2Channel q r₁ r₂ w.r = 1 := hw.1
    rw [su2Channel_eq_one_iff] at hwr
    have hw_odd : Odd w.r := by
      rcases hr1_odd with ⟨m₁, rfl⟩
      rcases hr2_odd with ⟨m₂, rfl⟩
      exact ⟨w.r / 2, by dsimp [a, b] at hwr; omega⟩
    exact ⟨w.r, hw_odd, w.hr_pos, w.hr_lt, hzw ▸ congrArg Primary.mk
      (KacIdx.ext rfl (by by_contra h; simp [ne_comm.mp h] at hws))⟩
  rcases (fusionCoeff_ne_zero_iff_raw a b z).mp hne with hw | hw
  · simpa [Primary.firstRow_def] using ext_w z hw rfl
  · simpa [Primary.firstRow_def] using ext_w z.flip hw (Primary.mk_flip z).symm

/-- Number of odd first-row indices $1 \le r < q$, equal to $\lfloor q / 2 \rfloor$, matching the
rank of $SO(3)_{\lfloor q / 2 \rfloor - 1}$. -/
theorem card_odd_firstRow (q : ℕ) :
    Nat.card { r : ℕ // 1 ≤ r ∧ r < q ∧ Odd r } = q / 2 := by
  let e : Fin (q / 2) ≃ { r : ℕ // 1 ≤ r ∧ r < q ∧ Odd r } :=
    { toFun := fun i ↦ ⟨2 * i.1 + 1, by omega, by omega, ⟨i.1, rfl⟩⟩
      invFun := fun r ↦ ⟨(r.1 - 1) / 2, by have := r.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun r ↦ Subtype.ext (by
        rcases r.2.2.2 with ⟨m, hm⟩
        dsimp
        omega) }
  rw [← Nat.card_congr e, Nat.card_fin]

/-- For odd $q = 2n + 3$, a first-row index $1 \le r < q$ is odd if and only if $r - 1$ belongs to
the adjoint even-spin subcategory `CategoryTheory.sl2AdjointSet n` of level $2n + 1$. -/
theorem mem_sl2AdjointSet_iff_odd {n r : ℕ} (hr1 : 1 ≤ r) (hrq : r < 2 * n + 3) :
    (⟨r - 1, by omega⟩ : CategoryTheory.sl2Alcove (2 * n + 1)) ∈
        CategoryTheory.sl2AdjointSet n ↔ Odd r := by
  rw [CategoryTheory.mem_sl2AdjointSet_iff]
  simp only [Nat.even_iff, Nat.odd_iff]
  omega

/-! ### Quantum Dimension Ratio $(-1)^{r+1}$ under Half-Integer-$k$ Flows -/

/-- Under a half-integer-$k$ flow $\mathcal{M}((Kq+J)/2, q) \to \mathcal{M}((Kq-J)/2, q)$, the
ratio of UV to IR quantum dimensions of $L_{(r, 1)}$ equals $(-1)^{r+1}$. -/
theorem qdim_firstRow_halfInt_ratio {K q J r : ℕ} (hK : Odd K) (_hJ1 : 1 ≤ J) (_hJq : J < 2 * q)
    (hpar : (K * q + J) % 2 = 0) (hsub : 2 ≤ (K * q - J) / 2)
    (hcop : Nat.Coprime ((K * q + J) / 2) q) (hr1 : 1 ≤ r) (hrq : r < q) :
    qdim (p := (K * q + J) / 2) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hrq) /
        qdim (p := (K * q - J) / 2) hsub (by omega) (Primary.firstRow hsub r hr1 hrq) =
      (-1 : ℝ) ^ (r + 1) := by
  set pPlus := (K * q + J) / 2
  set pMinus := (K * q - J) / 2
  have hle : J ≤ K * q := by omega
  have hcop_ir : Nat.Coprime pMinus q := (coprime_half_add_iff_sub hK hpar hle).mp hcop
  have hsum : pPlus + pMinus = K * q := halfInt_sum_eq hpar hle
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hargr :
      Real.pi * (pPlus : ℝ) / q * r =
        ((K * r : ℕ) : ℝ) * Real.pi - Real.pi * (pMinus : ℝ) / q * r := by
    have hsumR : (pPlus : ℝ) = (K : ℝ) * q - pMinus := by
      have : (pPlus : ℝ) + pMinus = (K : ℝ) * q := by exact_mod_cast hsum
      linarith
    rw [hsumR]
    push_cast
    field_simp [hq0]
  have harg1 :
      Real.pi * (pPlus : ℝ) / q = (K : ℝ) * Real.pi - Real.pi * (pMinus : ℝ) / q := by
    have har1 : Real.pi * (pPlus : ℝ) / q * (1 : ℕ) =
        ((K * 1 : ℕ) : ℝ) * Real.pi - Real.pi * (pMinus : ℝ) / q * (1 : ℕ) := by
      have hsumR : (pPlus : ℝ) = (K : ℝ) * q - pMinus := by
        have : (pPlus : ℝ) + pMinus = (K : ℝ) * q := by exact_mod_cast hsum
        linarith
      rw [hsumR]
      push_cast
      field_simp [hq0]
    simpa only [Nat.cast_one, mul_one] using har1
  rw [qdim_firstRow hcop (by omega) (by omega) r hr1 hrq,
    qdim_firstRow hcop_ir hsub (by omega) r hr1 hrq,
    hargr, harg1, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub]
  have hsin_r : Real.sin (Real.pi * (pMinus : ℝ) / q * r) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hcop_ir hr1 hrq
  have hsin_1 : Real.sin (Real.pi * (pMinus : ℝ) / q) ≠ 0 := by
    simpa using sin_pi_mul_coprime_ne_zero hcop_ir (by omega : 1 ≤ 1) (by omega : 1 < q)
  have hpow1 : (-1 : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow2 : (-1 : ℝ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign : (-1 : ℝ) ^ (K * r) / (-1 : ℝ) ^ K = (-1 : ℝ) ^ (r + 1) := by
    rw [div_eq_iff hpow2, ← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    rcases hK with ⟨m, rfl⟩
    have hmul : (2 * m + 1) * r = 2 * (m * r) + r := by ring
    omega
  set Sr := Real.sin (Real.pi * (pMinus : ℝ) / q * r)
  set S1 := Real.sin (Real.pi * (pMinus : ℝ) / q)
  rw [← hsign]
  field_simp [hsin_r, hsin_1, hpow1, hpow2]

/-- Quantum dimensions of the preserved odd-$r$ lines $L_{(r, 1)}$ match between UV and IR under
half-integer-$k$ flows. -/
theorem qdim_firstRow_halfInt_invariant {K q J r : ℕ} (hK : Odd K) (hJ1 : 1 ≤ J) (hJq : J < 2 * q)
    (hpar : (K * q + J) % 2 = 0) (hsub : 2 ≤ (K * q - J) / 2)
    (hcop : Nat.Coprime ((K * q + J) / 2) q) (hr_odd : Odd r) (hr1 : 1 ≤ r) (hrq : r < q) :
    qdim (p := (K * q + J) / 2) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hrq) =
      qdim (p := (K * q - J) / 2) hsub (by omega) (Primary.firstRow hsub r hr1 hrq) := by
  have hratio := qdim_firstRow_halfInt_ratio hK hJ1 hJq hpar hsub hcop hr1 hrq
  have hev : Even (r + 1) := by
    rcases hr_odd with ⟨m, rfl⟩
    exact ⟨m + 1, by omega⟩
  rw [hev.neg_one_pow] at hratio
  have hle : J ≤ K * q := by omega
  have hcop_ir := (coprime_half_add_iff_sub hK hpar hle).mp hcop
  have hir_ne := qdim_firstRow_ne_zero hcop_ir hsub (by omega) r hr1 hrq
  exact (div_eq_one_iff_eq hir_ne).mp hratio

/-! ### Spin Content of $\mathcal{H}_{L_{(3, 1)}}$ ($q \ge 4$) -/

private lemma spinContent_firstRow_three_step {p q : ℕ} (hp : 2 ≤ p) (hq : 4 ≤ q)
    (x y : KacIdx p q) (hs : x.s = y.s) (hsu2 : su2Channel q x.r y.r 3 = 1) :
    ((kacWeight p q x.r x.s - kacWeight p q y.r y.s : ℚ) : AddCircle (1 : ℚ)) = 0 ∨
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ q - 3 ∧
        (((kacWeight p q x.r x.s - kacWeight p q y.r y.s : ℚ) : AddCircle (1 : ℚ)) =
            (((p : ℚ) / q * (l + 1 : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∨
          ((kacWeight p q x.r x.s - kacWeight p q y.r y.s : ℚ) : AddCircle (1 : ℚ)) =
            (-(((p : ℚ) / q * (l + 1 : ℚ) : ℚ)) : AddCircle (1 : ℚ))) := by
  rw [su2Channel_eq_one_iff] at hsu2
  have := x.hr_pos
  have := x.hr_lt
  have := y.hr_pos
  have := y.hr_lt
  rcases show x.r = y.r ∨ x.r = y.r + 2 ∨ y.r = x.r + 2 by omega with h0 | hx | hy
  · left
    rw [h0, hs, sub_self, AddCircle.coe_zero]
  · right
    refine ⟨y.r, y.hr_pos, by omega, Or.inl ?_⟩
    rw [hs, hx, addCircle_one_coe_eq_iff]
    refine ⟨-(y.s : ℤ), ?_⟩
    rw [kacWeight_step_two_r p q y.r y.s (by omega) (by omega)]
    push_cast
    ring
  · right
    refine ⟨x.r, x.hr_pos, by omega, Or.inr ?_⟩
    rw [← hs, hy, ← AddCircle.coe_neg, addCircle_one_coe_eq_iff]
    refine ⟨(x.s : ℤ), ?_⟩
    rw [← neg_sub (kacWeight p q (x.r + 2) x.s),
      kacWeight_step_two_r p q x.r x.s (by omega) (by omega)]
    push_cast
    ring

/-- Spin content $\{h_c - h_d \pmod{\mathbb{Z}}\}$ of the defect Hilbert space
$\mathcal{H}_{L_{(3, 1)}}$ in $\mathcal{M}(p, q)$ for $q \ge 4$:
$\{0\} \cup \{\pm \frac{p}{q}(\ell + 1) \mid 1 \le \ell \le q - 3\}$. -/
theorem spinContent_firstRow_three {p q : ℕ} (hp : 2 ≤ p) (hq : 4 ≤ q) :
    spinContent (Primary.firstRow hp 3 (by omega) hq) =
      insert (0 : AddCircle (1 : ℚ)) { u | ∃ l : ℕ, 1 ≤ l ∧ l ≤ q - 3 ∧
        (u = (((p : ℚ) / q * (l + 1 : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∨
          u = (-(((p : ℚ) / q * (l + 1 : ℚ) : ℚ)) : AddCircle (1 : ℚ))) } := by
  ext u
  rw [mem_spinContent_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨c, d, hne, rfl⟩
    induction c using Primary.ind with | h x =>
    induction d using Primary.ind with | h y =>
    rw [fusionCoeff_mk_firstRow hp (by omega)] at hne
    have := su2Channel_le_one q x.r y.r 3
    have := su2Channel_le_one q x.r y.r (q - 3)
    rcases (show (x.s = y.s ∧ su2Channel q x.r y.r 3 = 1) ∨
        (x.s + y.s = p ∧ su2Channel q x.r y.r (q - 3) = 1) by split_ifs at hne <;> omega) with
      ⟨hs, hsu2⟩ | ⟨hsum, hsu2⟩
    · rw [Primary.weight_mk, Primary.weight_mk]
      exact spinContent_firstRow_three_step hp hq x y hs hsu2
    · have hflip_r : su2Channel q x.r y.flip.r 3 = 1 := by
        rw [KacIdx.flip_r, su2Channel_comm, show (3 : ℕ) = q - (q - 3) by omega,
          su2Channel_flip_left_right y.r x.r (q - 3) y.hr_pos y.hr_lt x.hr_pos x.hr_lt
            (by omega) (by omega), su2Channel_comm]
        exact hsu2
      rw [Primary.weight_mk, ← Primary.mk_flip y, Primary.weight_mk]
      exact spinContent_firstRow_three_step hp hq x y.flip (by rw [KacIdx.flip_s]; omega) hflip_r
  · rintro (rfl | ⟨l, hl1, hlq, rfl | rfl⟩)
    · let c0 := Primary.mk (⟨2, 1, by omega, by omega, le_rfl, hp⟩ : KacIdx p q)
      refine ⟨c0, c0, ?_, ?_⟩
      · rw [fusionCoeff_mk_firstRow hp (by omega)]
        have hch : su2Channel q 2 2 3 = 1 := (su2Channel_eq_one_iff q 2 2 3).mpr (by omega)
        simp [hch]
      · simp
    · refine ⟨Primary.mk ⟨l + 2, 1, by omega, by omega, le_rfl, hp⟩,
        Primary.mk ⟨l, 1, by omega, by omega, le_rfl, hp⟩, ?_, ?_⟩
      · rw [fusionCoeff_mk_firstRow hp (by omega)]
        have hch : su2Channel q (l + 2) l 3 = 1 :=
          (su2Channel_eq_one_iff q (l + 2) l 3).mpr (by omega)
        simp [hch]
      · rw [Primary.weight_mk, Primary.weight_mk, addCircle_one_coe_eq_iff]
        refine ⟨1, ?_⟩
        rw [kacWeight_step_two_r p q l 1 (by omega) (by omega)]
        push_cast
        ring
    · refine ⟨Primary.mk ⟨l, 1, by omega, by omega, le_rfl, hp⟩,
        Primary.mk ⟨l + 2, 1, by omega, by omega, le_rfl, hp⟩, ?_, ?_⟩
      · rw [fusionCoeff_mk_firstRow hp (by omega)]
        have hch : su2Channel q l (l + 2) 3 = 1 :=
          (su2Channel_eq_one_iff q l (l + 2) 3).mpr (by omega)
        simp [hch]
      · rw [Primary.weight_mk, Primary.weight_mk, ← AddCircle.coe_neg, addCircle_one_coe_eq_iff]
        refine ⟨-1, ?_⟩
        rw [← neg_sub (kacWeight p q (l + 2) 1),
          kacWeight_step_two_r p q l 1 (by omega) (by omega)]
        push_cast
        ring

/-- Equality of the defect spin content of $\mathcal{H}_{L_{(3, 1)}}$ between the UV and IR
theories of a half-integer-$k$ flow for $q \ge 4$. -/
theorem spinContent_firstRow_three_halfInt_rg_eq {K q J : ℕ} (_hK : Odd K) (_hJ1 : 1 ≤ J)
    (_hJq : J < 2 * q) (hpar : (K * q + J) % 2 = 0) (hq : 4 ≤ q)
    (hsub : 2 ≤ (K * q - J) / 2) :
    spinContent (Primary.firstRow (p := (K * q + J) / 2) (by omega) 3 (by omega) hq) =
      spinContent (Primary.firstRow (p := (K * q - J) / 2) hsub 3 (by omega) hq) := by
  set pPlus := (K * q + J) / 2
  set pMinus := (K * q - J) / 2
  have hsum : pPlus + pMinus = K * q := halfInt_sum_eq hpar (by omega)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hopp (l : ℕ) :
      (((pPlus : ℚ) / q * (l + 1 : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
        (-(((pMinus : ℚ) / q * (l + 1 : ℚ) : ℚ)) : AddCircle (1 : ℚ)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    refine ⟨((K * (l + 1) : ℕ) : ℤ), ?_⟩
    have hsumQ : (pPlus : ℚ) + pMinus = (K : ℚ) * q := by exact_mod_cast hsum
    rw [zsmul_eq_mul, mul_one]
    push_cast
    have hid : (pPlus : ℚ) / q * (l + 1 : ℚ) + pMinus / q * (l + 1 : ℚ) =
        ((pPlus : ℚ) + pMinus) / q * (l + 1 : ℚ) := by ring
    rw [hid, hsumQ]
    field_simp [hq0]
  rw [spinContent_firstRow_three (p := pPlus) (by omega) hq,
    spinContent_firstRow_three (p := pMinus) hsub hq]
  ext u
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨l, hl1, hlq, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨l, hl1, hlq, Or.inr (hopp l)⟩
    · exact Or.inr ⟨l, hl1, hlq, Or.inl (by rw [hopp l, neg_neg])⟩
  · rintro (rfl | ⟨l, hl1, hlq, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨l, hl1, hlq, Or.inr (by rw [hopp l, neg_neg])⟩
    · exact Or.inr ⟨l, hl1, hlq, Or.inl (hopp l).symm⟩

/-! ### The $k = 1/2$ Flow and Fate of $\mathbb{Z}_2$ Symmetry for Odd $q$ -/

/-- Under the $(p, q) \leftrightarrow (q, p)$ notation swap, $\phi_{(1, 2)}$ of $\mathcal{M}(q, p)$
has the exact same conformal weight as $\phi_{(2, 1)}$ of $\mathcal{M}(p, q)$. -/
theorem kacWeight_swap_one_two (p q : ℕ) : kacWeight q p 1 2 = kacWeight p q 2 1 := by
  simp only [kacWeight_def]
  push_cast
  ring

/-- For $k = 1/2$ ($K = 1$), the deforming operator $\phi_{(1, 2)}$ in $\mathcal{M}((q + J) / 2, q)$
has conformal weight $(2q - J) / (2(q + J)) \in (0, 1)$ when $1 \le J < 2q$ and $2 \mid (q + J)$. -/
theorem kacWeight_half_one_two {q J : ℕ} (hJ1 : 1 ≤ J) (hJq : J < 2 * q)
    (hpar : (q + J) % 2 = 0) :
    kacWeight ((1 * q + J) / 2) q 1 2 = (2 * (q : ℚ) - J) / (2 * (q + J)) ∧
      0 < kacWeight ((1 * q + J) / 2) q 1 2 ∧ kacWeight ((1 * q + J) / 2) q 1 2 < 1 := by
  set p := (1 * q + J) / 2
  have h2p : 2 * p = q + J := by omega
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq_pos
  have hJQ : (0 : ℚ) < J := by exact_mod_cast hJ1
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp_pos
  have h2pQ : 2 * (p : ℚ) = (q : ℚ) + J := by exact_mod_cast h2p
  have hval : kacWeight p q 1 2 = (2 * (q : ℚ) - J) / (2 * (q + J)) := by
    rw [kacWeight_one_sub_one_sq p q 2 hp_pos hq_pos]
    have hqj : (q : ℚ) + J ≠ 0 := by linarith
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hpQ.ne') (mul_ne_zero (by norm_num) hqj),
      show (4 : ℚ) * p = 2 * (2 * p) by ring, h2pQ]
    ring
  have hnum_pos : (0 : ℚ) < 2 * (q : ℚ) - J := sub_pos.mpr (by exact_mod_cast hJq)
  have hden_pos : (0 : ℚ) < 2 * ((q : ℚ) + J) := by linarith
  have hlt1 : 2 * (q : ℚ) - J < 2 * ((q : ℚ) + J) := by linarith
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    exact div_pos hnum_pos hden_pos
  · rw [hval, div_lt_one hden_pos]
    exact hlt1

/-- The $\mathbb{Z}_2$ defect line $L_{(q - 1, 1)}$ commutes with an even-column deformation
$\phi_{(1, s)}$ if and only if $q$ is even. -/
theorem z2Line_commutes_firstCol_even_iff_even_q {p q : ℕ} (hpq : Nat.Coprime p q)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) (hs_even : Even s) :
    CommutesWithPrimary hp hq (Primary.z2Line hp hq) (Primary.firstCol hq s hs1 hsp) ↔
      Even q := by
  have hp3 : 3 ≤ p := by rcases hs_even with ⟨m, rfl⟩; omega
  rcases Nat.lt_trichotomy q 2 with hlt | rfl | hgt
  · omega
  · constructor
    · intro _; exact ⟨1, rfl⟩
    · intro _
      rw [Primary.z2Line_eq_vac_of_q_eq_two hp, CommutesWithPrimary_def]
      intro u v
      rw [verlindeAction_vac_left hpq hp le_rfl, verlindeAction_vac_left hpq hp le_rfl,
        mul_one, one_mul]
  · rw [Primary.z2Line_def,
      commutesWithPrimary_firstRow_firstCol_even_iff_odd hpq hp3 hgt s hs1 hsp hs_even
        (q - 1) (by omega) (by omega)]
    simp only [Nat.even_iff, Nat.odd_iff]
    omega

/-- When $q$ is odd, every even-column primary $\phi_{(1, s)}$ (in particular the half-integer-$k$
deforming operator $\phi_{(1, K+1)}$) is odd ($\mathbb{Z}_2$-charge $1$) under the $\mathbb{Z}_2$
invertible symmetry. -/
theorem z2Charge_firstCol_even_of_odd_q {p q : ℕ} (hpq : Nat.Coprime p q) (hq : 2 ≤ q)
    (hq_odd : Odd q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) (hs_even : Even s) :
    (Primary.firstCol hq s hs1 hsp).z2Charge hpq = 1 := by
  rw [Primary.firstCol_def, Primary.z2Charge_mk, kacZ2Charge_def]
  have hne_q : ¬ Even q := Nat.not_even_iff_odd.mpr hq_odd
  simp only [hne_q, ↓reduceIte]
  rcases hs_even with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have h1 : (((2 * (m - 1) + 1 : ℕ) : ZMod 2)) = ((1 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega
  split_ifs
  · rw [show m + m - 1 = 2 * (m - 1) + 1 by omega]
    exact h1
  · rw [show 1 + (m + m) - 2 = 2 * (m - 1) + 1 by omega]
    exact h1

/-- When $K$, $q$, and $J$ are all odd (with $q \ge 3$ and $p_- \ge 3$), the UV and IR theories of
$\mathcal{M}((Kq+J)/2, q) \to \mathcal{M}((Kq-J)/2, q)$ have opposite $\mathbb{Z}_2$-anomaly types:
one has $d_{(q-1,1)} = -1$ and defect spin content $\{\pm 1/4\}$ while the other has
$d_{(q-1,1)} = 1$ and defect spin content $\{0, 1/2\}$, and the IR theory recovers the full
$SU(2)_{q-2}$ fusion ring. -/
theorem z2Line_halfInt_flips_anomaly {K q J : ℕ} (hK : Odd K) (hq_odd : Odd q) (hq : 3 ≤ q)
    (hJ_odd : Odd J) (_hJ1 : 1 ≤ J) (_hJq : J < 2 * q) (hsub : 3 ≤ (K * q - J) / 2)
    (hcop : Nat.Coprime ((K * q + J) / 2) q) :
    ((qdim (p := (K * q + J) / 2) (by omega) (by omega)
          (Primary.z2Line (q := q) (by omega) (by omega)) = -1 ∧
        spinContent (Primary.z2Line (p := (K * q + J) / 2) (q := q) (by omega) (by omega)) =
          {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))} ∧
        qdim (p := (K * q - J) / 2) (by omega) (by omega)
          (Primary.z2Line (q := q) (by omega) (by omega)) = 1 ∧
        spinContent (Primary.z2Line (p := (K * q - J) / 2) (q := q) (by omega) (by omega)) =
          {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))}) ∨
      (qdim (p := (K * q + J) / 2) (by omega) (by omega)
          (Primary.z2Line (q := q) (by omega) (by omega)) = 1 ∧
        spinContent (Primary.z2Line (p := (K * q + J) / 2) (q := q) (by omega) (by omega)) =
          {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} ∧
        qdim (p := (K * q - J) / 2) (by omega) (by omega)
          (Primary.z2Line (q := q) (by omega) (by omega)) = -1 ∧
        spinContent (Primary.z2Line (p := (K * q - J) / 2) (q := q) (by omega) (by omega)) =
          {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))})) ∧
      (∀ r₁ r₂ r₃ (hr11 : 1 ≤ r₁) (hr1q : r₁ < q) (hr21 : 1 ≤ r₂) (hr2q : r₂ < q)
        (hr31 : 1 ≤ r₃) (hr3q : r₃ < q),
        fusionCoeff (Primary.firstRow (p := (K * q - J) / 2) (by omega) r₁ hr11 hr1q)
            (Primary.firstRow (p := (K * q - J) / 2) (by omega) r₂ hr21 hr2q)
            (Primary.firstRow (p := (K * q - J) / 2) (by omega) r₃ hr31 hr3q) =
          CategoryTheory.sl2Fusion (q - 2)
            ⟨r₁ - 1, by omega⟩ ⟨r₂ - 1, by omega⟩ ⟨r₃ - 1, by omega⟩) := by
  set pPlus := (K * q + J) / 2
  set pMinus := (K * q - J) / 2
  have hpar : (K * q + J) % 2 = 0 := by
    have hmul : Odd (K * q) := hK.mul hq_odd
    rcases hmul with ⟨a, ha⟩
    rcases hJ_odd with ⟨c, hc⟩
    rw [ha, hc]
    omega
  have hle : J ≤ K * q := by omega
  have hcop_ir : Nat.Coprime pMinus q := (coprime_half_add_iff_sub hK hpar hle).mp hcop
  have hsum_odd : Odd (pPlus + pMinus) := by
    rw [halfInt_sum_eq hpar hle]
    exact hK.mul hq_odd
  have hflip : (Odd pPlus ∧ Even pMinus) ∨ (Even pPlus ∧ Odd pMinus) := by
    rcases hsum_odd with ⟨m, hm⟩
    rcases Nat.even_or_odd pPlus with ⟨a, ha⟩ | ⟨a, ha⟩
    · right; refine ⟨⟨a, ha⟩, ⟨(pMinus - 1) / 2, by omega⟩⟩
    · left; refine ⟨⟨a, ha⟩, ⟨pMinus / 2, by omega⟩⟩
  refine ⟨?_, fun r₁ r₂ r₃ hr11 hr1q hr21 hr2q hr31 hr3q ↦
    fusionCoeff_firstRow_eq_sl2Fusion hsub (by omega) r₁ r₂ r₃ hr11 hr1q hr21 hr2q hr31 hr3q⟩
  rcases hflip with ⟨hp_odd, hm_ev⟩ | ⟨hp_ev, hm_odd⟩
  · left
    exact ⟨qdim_z2Line_eq_neg_one hcop (by omega) (by omega) hp_odd hq_odd,
      spinContent_z2Line_anomalous hcop (by omega) hq hp_odd hq_odd,
      qdim_z2Line_eq_one hcop_ir (by omega) (by omega) (Or.inl hm_ev),
      spinContent_z2Line_nonanomalous hcop_ir hsub hq (Or.inl hm_ev)⟩
  · right
    exact ⟨qdim_z2Line_eq_one hcop (by omega) (by omega) (Or.inl hp_ev),
      spinContent_z2Line_nonanomalous hcop (by omega) hq (Or.inl hp_ev),
      qdim_z2Line_eq_neg_one hcop_ir (by omega) (by omega) hm_odd hq_odd,
      spinContent_z2Line_anomalous hcop_ir hsub hq hm_odd hq_odd⟩

/-- Concrete non-vacuity witnesses for `z2Line_halfInt_flips_anomaly`:
$\mathcal{M}(10, 3) \to \mathcal{M}(5, 3)$ ($K = 5, J = 5$) flips non-anomalous $\mathbb{Z}_2$ to
anomalous $\mathbb{Z}_2$, while $\mathcal{M}(9, 5) \to \mathcal{M}(6, 5)$ ($K = 3, J = 3$) flips
anomalous $\mathbb{Z}_2$ to non-anomalous $\mathbb{Z}_2$. -/
theorem halfInt_anomaly_flip_witnesses :
    (qdim (p := 10) (q := 3) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1 ∧
      qdim (p := 5) (q := 3) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = -1) ∧
    (qdim (p := 9) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = -1 ∧
      qdim (p := 6) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1) := by
  refine ⟨⟨qdim_z2Line_eq_one (by decide) (by omega) (by omega) (Or.inl ⟨5, rfl⟩),
    qdim_z2Line_eq_neg_one (by decide) (by omega) (by omega) ⟨2, rfl⟩ ⟨1, rfl⟩⟩,
    ⟨qdim_z2Line_eq_neg_one (by decide) (by omega) (by omega) ⟨4, rfl⟩ ⟨2, rfl⟩,
    qdim_z2Line_eq_one (by decide) (by omega) (by omega) (Or.inl ⟨3, rfl⟩)⟩⟩

end Papers.arxiv_2407_21353
