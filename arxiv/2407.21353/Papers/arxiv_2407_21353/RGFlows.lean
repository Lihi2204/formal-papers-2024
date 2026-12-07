module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahilo Tanaka, Yu Nakayama, "Infinitely
   many new renormalization group flows between Virasoro minimal models from non-invertible
   symmetries", arXiv:2407.21353 (v3), https://arxiv.org/abs/2407.21353. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21353.Z2AndSpin
public import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Integer-$k$ Renormalization Group Flows, RG Invariants, and Singlet Deformations

Formalizes Section 3.1 ($\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$) and Section 5
($I$-monotonicity) of Tanaka--Nakayama (`arXiv:2407.21353v3`, `minimalmodelRGflow.tex`).

## Source correspondence & errata

- §2.3 (`minimalmodelRGflow.tex:223-230`), §3.1 (`minimalmodelRGflow.tex:279-350`), §5
  (`minimalmodelRGflow.tex:639`): `lambdaRange`, `CommutesWithPrimary`,
  `commutesWithPrimary_firstRow_firstCol_odd`, `qdim_firstRow_rg_invariant`, `qdim_two_one_eq_iff`,
  `card_qdim_two_one_classes`, `fusionCoeff_firstRow_closed`, `fusionCoeff_firstRow_eq_sl2Fusion`,
  `fusionCoeff_mk_firstRow`, `spinContentHalf_firstRow_two`, `spinContentHalf_firstRow_two_rg_eq`,
  `spinContentHalf_firstRow_two_eq_iff`, `spinContent_firstRow_two`,
  `spinContent_firstRow_two_rg_subset`, `spinContent_firstRow_two_rg_eq`, `RGFlowStep`,
  `rgFlowStep_preserves_invariants`, `rgFlowChain_preserves_qdim`, `rgFlowChain_complete`,
  `IsSinglet`, `isSinglet_iff_exists_firstCol_odd`, `isSinglet_iff_commutes_vac`,
  `kacWeight_firstCol_odd_leastRelevant`, `relevantSingletCount`,
  `nontrivialRelevantSingletCount_M7_4_eq_M5_4`, `kacWeight_deform_strictAnti_I`,
  `effCentralCharge_diff_strictMono_I`.
- Errata (`minimalmodelRGflow.tex:292`, `:318`, `:323`): sharp `lambdaRange` includes
  `1 + |2k + 1 - σ|`; `d_{(2,1)}` depends on `p % (2q)` up to sign;
  `N_{(s,m)(t,n)}^{(r,1)}` includes `m + n = p`.
-/

public section

namespace Papers.arxiv_2407_21353

private lemma rawFusion_eq_one_iff {p q : ℕ} (a b c : KacIdx p q) :
    rawFusion p q a b c = 1 ↔ su2Channel q a.r b.r c.r = 1 ∧ su2Channel p a.s b.s c.s = 1 := by
  have := su2Channel_le_one q a.r b.r c.r; have := su2Channel_le_one p a.s b.s c.s
  rw [rawFusion_def]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩

private lemma fusionCoeff_ne_zero_iff_raw {p q : ℕ} (a b c : KacIdx p q) :
    fusionCoeff (Primary.mk a) (Primary.mk b) (Primary.mk c) ≠ 0 ↔
      rawFusion p q a b c = 1 ∨ rawFusion p q a b c.flip = 1 := by
  have := rawFusion_le_one p q a b c; have := rawFusion_le_one p q a b c.flip
  rw [fusionCoeff_mk]; omega

/-! ### Fusion Expansion of $\phi_{(1, 2k+1)} \times \phi_{(\rho, \sigma)}$ -/

/-- Sharp fusion index set $\Lambda$ for $\phi_{(1, 2k+1)} \times \phi_{(\rho, \sigma)}$ in
$\mathcal{M}(kq + I, q)$. -/
def lambdaRange (k q I σ : ℕ) : Finset ℕ :=
  (Finset.Icc (1 + Int.natAbs ((2 * k + 1 : ℤ) - σ))
      (min (2 * k + σ) (2 * (k * q + I) - 2 - 2 * k - σ))).filter (fun l ↦ (l + σ) % 2 = 0)

theorem lambdaRange_def (k q I σ : ℕ) :
    lambdaRange k q I σ = (Finset.Icc (1 + Int.natAbs ((2 * k + 1 : ℤ) - σ))
      (min (2 * k + σ) (2 * (k * q + I) - 2 - 2 * k - σ))).filter (fun l ↦ (l + σ) % 2 = 0) := by
  unfold lambdaRange; rfl

theorem mem_lambdaRange_iff {k q I σ l : ℕ} :
    l ∈ lambdaRange k q I σ ↔ 1 + Int.natAbs ((2 * k + 1 : ℤ) - σ) ≤ l ∧
      l ≤ min (2 * k + σ) (2 * (k * q + I) - 2 - 2 * k - σ) ∧ (l + σ) % 2 = 0 := by
  rw [lambdaRange_def, Finset.mem_filter, Finset.mem_Icc]; tauto

theorem su2Channel_firstCol_odd_eq_one_iff (k q I σ l : ℕ) :
    su2Channel (k * q + I) (2 * k + 1) σ l = 1 ↔ l ∈ lambdaRange k q I σ := by
  rw [su2Channel_eq_one_iff, mem_lambdaRange_iff]; omega

theorem lambdaRange_bounds {k q I σ l : ℕ} (hl : l ∈ lambdaRange k q I σ) :
    1 ≤ l ∧ l < k * q + I := by
  rw [mem_lambdaRange_iff] at hl; omega

theorem fusionCoeff_firstCol_odd_mk {k q I : ℕ} (hq : 2 ≤ q) (hk : 2 * k + 1 < k * q + I)
    (ρ σ : ℕ) (hρ1 : 1 ≤ ρ) (hρq : ρ < q) (hσ1 : 1 ≤ σ) (hσp : σ < k * q + I)
    (c : Primary (k * q + I) q) :
    fusionCoeff (Primary.firstCol (p := k * q + I) hq (2 * k + 1) (by omega) hk)
        (Primary.mk ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩) c ≠ 0 ↔
      ∃ (l : ℕ) (hl : l ∈ lambdaRange k q I σ), c = Primary.mk ⟨ρ, l, hρ1, hρq,
        (lambdaRange_bounds hl).1, (lambdaRange_bounds hl).2⟩ := by
  induction c using Primary.ind with | h z =>
  let a : KacIdx (k * q + I) q := ⟨1, 2 * k + 1, le_rfl, by omega, by omega, hk⟩
  let b : KacIdx (k * q + I) q := ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩
  rw [Primary.firstCol_def]; constructor
  · intro hne
    have ext (w : KacIdx (k * q + I) q) (hw : rawFusion (k * q + I) q a b w = 1)
        (hzw : Primary.mk z = Primary.mk w) : ∃ (l : ℕ) (hl : l ∈ lambdaRange k q I σ),
          Primary.mk z = Primary.mk ⟨ρ, l, hρ1, hρq, (lambdaRange_bounds hl).1,
            (lambdaRange_bounds hl).2⟩ := by
      rw [rawFusion_eq_one_iff] at hw
      have hwr : su2Channel q 1 ρ w.r = 1 := hw.1
      rw [su2Channel_one_left ρ w.r hρ1 hρq] at hwr
      exact ⟨w.s, (su2Channel_firstCol_odd_eq_one_iff k q I σ w.s).mp hw.2,
        hzw ▸ congrArg Primary.mk (KacIdx.ext (by by_contra h; simp [h] at hwr : ρ = w.r).symm rfl)⟩
    rcases (fusionCoeff_ne_zero_iff_raw a b z).mp hne with hw | hw
    · exact ext z hw rfl
    · exact ext z.flip hw (Primary.mk_flip z).symm
  · rintro ⟨l, hl, hcz⟩
    let w : KacIdx (k * q + I) q :=
      ⟨ρ, l, hρ1, hρq, (lambdaRange_bounds hl).1, (lambdaRange_bounds hl).2⟩
    exact hcz ▸ (fusionCoeff_ne_zero_iff_raw a b w).mpr (Or.inl <|
      (rawFusion_eq_one_iff a b w).mpr ⟨by
        change su2Channel q 1 ρ ρ = 1; simp [su2Channel_one_left ρ ρ hρ1 hρq],
        (su2Channel_firstCol_odd_eq_one_iff k q I σ l).mpr hl⟩)

/-! ### Commutation of $L_{(r, 1)}$ with $\phi_{(1, 2l+1)}$ on Primary States -/

/-- A topological defect line $L_a$ commutes with a primary operator $\phi_b$ on all primary
states. -/
def CommutesWithPrimary {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (a b : Primary p q) : Prop :=
  ∀ u v : Primary p q, (fusionCoeff b u v : ℝ) * verlindeAction hp hq a v =
    verlindeAction hp hq a u * (fusionCoeff b u v : ℝ)

theorem CommutesWithPrimary_def {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (a b : Primary p q) :
    CommutesWithPrimary hp hq a b ↔ ∀ u v : Primary p q,
      (fusionCoeff b u v : ℝ) * verlindeAction hp hq a v =
        verlindeAction hp hq a u * (fusionCoeff b u v : ℝ) := by
  unfold CommutesWithPrimary; rfl

theorem verlindeAction_firstRow_mk {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) (x : KacIdx p q) :
    verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk x) =
      (-1 : ℝ) ^ ((r - 1) * x.s) * Real.sin (Real.pi * (p : ℝ) / q * r * x.r) /
        Real.sin (Real.pi * (p : ℝ) / q * x.r) := by
  rw [verlindeAction_def, Primary.firstRow_def, Primary.vac_eq_mk,
    Primary.sMatrix_mk, Primary.sMatrix_mk, modularS_def, modularS_def]
  have hpq0 : (0 : ℝ) < p * q := by exact_mod_cast (by nlinarith : 0 < p * q)
  have hsqrt : (2 : ℝ) * Real.sqrt (2 / ((p : ℝ) * q)) ≠ 0 := by positivity
  have hsp : Real.sin ((q : ℝ) * Real.pi * (x.s : ℝ) / p) ≠ 0 := by
    convert sin_pi_mul_coprime_ne_zero hpq.symm x.hs_pos x.hs_lt using 2; ring
  have hsq : Real.sin ((p : ℝ) * Real.pi * (x.r : ℝ) / q) ≠ 0 := by
    convert sin_pi_mul_coprime_ne_zero hpq x.hr_pos x.hr_lt using 2; ring
  have hpow : (-1 : ℝ) ^ (1 + 1 * x.r + r * x.s) =
      (-1 : ℝ) ^ (1 + 1 * x.r + 1 * x.s) * (-1 : ℝ) ^ ((r - 1) * x.s) := by
    rw [← pow_add]; apply neg_one_pow_eq_of_mod_two_eq
    cases r with | zero => omega | succ r' => simp only [Nat.add_sub_cancel, add_mul]; omega
  simp only [KacIdx.vac_r, KacIdx.vac_s, Nat.cast_one, mul_one]
  rw [hpow, show Real.pi * (p : ℝ) / q * (r : ℝ) * (x.r : ℝ) =
      (p : ℝ) * Real.pi * (r : ℝ) * (x.r : ℝ) / q by ring,
    show Real.pi * (p : ℝ) / q * (x.r : ℝ) = (p : ℝ) * Real.pi * (x.r : ℝ) / q by ring,
    show Real.pi * (q : ℝ) / p * (x.s : ℝ) = (q : ℝ) * Real.pi * (x.s : ℝ) / p by ring]
  field_simp [hsqrt, hsp, hsq]

private lemma verlindeAction_firstRow_two_mk {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) (x : KacIdx p q) :
    verlindeAction hp (by omega) (Primary.firstRow hp 2 (by omega) hq) (Primary.mk x) =
      (-1 : ℝ) ^ x.s * (2 * Real.cos (Real.pi * (p : ℝ) / q * x.r)) := by
  rw [verlindeAction_firstRow_mk hpq hp (by omega) 2 (by omega) hq x,
    show (2 - 1) * x.s = x.s by omega,
    show Real.pi * (p : ℝ) / q * (2 : ℕ) * x.r = 2 * (Real.pi * p / q * x.r) by push_cast; ring,
    Real.sin_two_mul, show (-1 : ℝ) ^ x.s * (2 * Real.sin (Real.pi * p / q * x.r) *
      Real.cos (Real.pi * p / q * x.r)) / Real.sin (Real.pi * p / q * x.r) =
      (-1 : ℝ) ^ x.s * (2 * Real.cos (Real.pi * p / q * x.r)) *
      (Real.sin (Real.pi * p / q * x.r) / Real.sin (Real.pi * p / q * x.r)) by ring,
    div_self (sin_pi_mul_coprime_ne_zero hpq x.hr_pos x.hr_lt), mul_one]

theorem verlindeAction_firstRow_eq_of_same_r_mk {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) {x y : KacIdx p q}
    (hr : x.r = y.r) (hpar : (x.s + y.s) % 2 = 0) :
    verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk x) =
      verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk y) := by
  rw [verlindeAction_firstRow_mk hpq hp hq r hr1 hrq x,
    verlindeAction_firstRow_mk hpq hp hq r hr1 hrq y, hr,
    neg_one_pow_eq_of_mod_two_eq (b := (r - 1) * y.s)
      (by simp [Nat.mul_mod, show x.s % 2 = y.s % 2 by omega])]

theorem verlindeAction_firstRow_eq_of_same_r {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) (ρ l σ : ℕ)
    (hρ1 : 1 ≤ ρ) (hρq : ρ < q) (hl1 : 1 ≤ l) (hlp : l < p) (hσ1 : 1 ≤ σ) (hσp : σ < p)
    (hpar : (l + σ) % 2 = 0) :
    verlindeAction hp hq (Primary.firstRow hp r hr1 hrq)
        (Primary.mk ⟨ρ, l, hρ1, hρq, hl1, hlp⟩) =
      verlindeAction hp hq (Primary.firstRow hp r hr1 hrq)
        (Primary.mk ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩) :=
  verlindeAction_firstRow_eq_of_same_r_mk hpq hp hq r hr1 hrq rfl hpar

private lemma fusionCoeff_firstCol_odd_extract {p q : ℕ} (hq : 2 ≤ q) (l : ℕ)
    (hlp : 2 * l + 1 < p) (x y : KacIdx p q)
    (hne : fusionCoeff (Primary.firstCol hq (2 * l + 1) (by omega) hlp)
      (Primary.mk x) (Primary.mk y) ≠ 0) :
    ∃ z : KacIdx p q, Primary.mk y = Primary.mk z ∧ z.r = x.r ∧ (z.s + x.s) % 2 = 0 := by
  let a : KacIdx p q := ⟨1, 2 * l + 1, le_rfl, by omega, by omega, hlp⟩
  rw [Primary.firstCol_def] at hne
  have ex (w : KacIdx p q) (hw : rawFusion p q a x w = 1) (hyw : Primary.mk y = Primary.mk w) :
      ∃ z : KacIdx p q, Primary.mk y = Primary.mk z ∧ z.r = x.r ∧ (z.s + x.s) % 2 = 0 := by
    rw [rawFusion_eq_one_iff] at hw
    have hwr : su2Channel q 1 x.r w.r = 1 := hw.1
    rw [su2Channel_one_left x.r w.r x.hr_pos x.hr_lt] at hwr
    have hws : su2Channel p (2 * l + 1) x.s w.s = 1 := hw.2
    rw [su2Channel_eq_one_iff] at hws
    exact ⟨w, hyw, (by by_contra h; simp [h] at hwr : x.r = w.r).symm, by omega⟩
  rcases (fusionCoeff_ne_zero_iff_raw a x y).mp hne with hw | hw
  · exact ex y hw rfl
  · exact ex y.flip hw (Primary.mk_flip y).symm

/-- Every first-row topological defect line $L_{(r, 1)}$ commutes with every odd-column primary
$\phi_{(1, 2l+1)}$ on all primary states (Eq. (24), `minimalmodelRGflow.tex:304`). -/
theorem commutesWithPrimary_firstRow_firstCol_odd {p q : ℕ} (hpq : Nat.Coprime p q)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) (l : ℕ) (hlp : 2 * l + 1 < p) :
    CommutesWithPrimary hp hq (Primary.firstRow hp r hr1 hrq)
      (Primary.firstCol hq (2 * l + 1) (by omega) hlp) := by
  rw [CommutesWithPrimary_def]; intro u v
  by_cases h0 : fusionCoeff (Primary.firstCol hq (2 * l + 1) (by omega) hlp) u v = 0
  · simp [h0]
  · induction u using Primary.ind with | h x => induction v using Primary.ind with | h y =>
    rcases fusionCoeff_firstCol_odd_extract hq l hlp x y h0 with ⟨z, hyz, hzr, hpar⟩
    rw [hyz, verlindeAction_firstRow_eq_of_same_r_mk hpq hp hq r hr1 hrq hzr hpar, mul_comm]

private lemma cos_pi_mul_div_ne_zero {p q : ℕ} (hpq : Nat.Coprime p q) (hq : 3 ≤ q) :
    Real.cos (Real.pi * (p : ℝ) / q) ≠ 0 := by
  intro hcos; rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ : (p : ℤ) * 2 = (2 * k + 1) * q := by
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero (by field_simp [hq0] at hk ⊢; linarith) :
      (p : ℝ) * 2 = (2 * k + 1) * q)
  have := Nat.le_of_dvd zero_lt_two
    (hpq.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp ⟨2 * k + 1, by push_cast; linarith⟩))
  omega

/-- A first-column primary $\phi_{(1, s)}$ has the vacuum action of every $L_{(r, 1)}$ iff
$s$ is odd. -/
theorem firstCol_commutes_vac_iff_odd {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) :
    (∀ r (hr1 : 1 ≤ r) (hrq : r < q),
      verlindeAction hp (by omega) (Primary.firstRow hp r hr1 hrq)
        (Primary.firstCol (by omega) s hs1 hsp) =
      qdim hp (by omega) (Primary.firstRow hp r hr1 hrq)) ↔ Odd s := by
  constructor
  · intro h; have h2 := h 2 (by omega) hq
    rw [Primary.firstCol_def, verlindeAction_firstRow_two_mk hpq hp hq
        ⟨1, s, le_rfl, by omega, hs1, hsp⟩, qdim_two_one hpq hp hq] at h2
    simp only [Nat.cast_one, mul_one] at h2
    have hneg1 : (-1 : ℝ) ^ s = -1 := by
      rcases mul_eq_zero.mp (by linarith [h2] :
          ((-1 : ℝ) ^ s + 1) * (2 * Real.cos (Real.pi * (p : ℝ) / q)) = 0) with h0 | h0
      · linarith
      · exact absurd h0 (mul_ne_zero two_ne_zero (cos_pi_mul_div_ne_zero hpq hq))
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | hs_odd
    · linarith [show (-1 : ℝ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]
    · exact hs_odd
  · rintro ⟨l, rfl⟩ r hr1 hrq
    have hv := commutesWithPrimary_firstRow_firstCol_odd hpq hp (by omega) r hr1 hrq l hsp
      (Primary.vac hp (by omega)) (Primary.firstCol (by omega) (2 * l + 1) (by omega) hsp)
    rw [fusionCoeff_vac_right hpq hp (by omega)] at hv
    simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
    rw [hv, qdim_eq_div, verlindeAction_def]

/-! ### Quantum Dimension RG Invariance and $\varphi(q)$ Classification -/

private lemma coprime_mul_add {k q I : ℕ} (hIq : Nat.Coprime I q) : Nat.Coprime (k * q + I) q := by
  rwa [add_comm, Nat.coprime_add_mul_right_left]

private lemma coprime_mul_sub {k q I : ℕ} (hle : I ≤ k * q) (hIq : Nat.Coprime I q) :
    Nat.Coprime (k * q - I) q := by
  rw [Nat.coprime_iff_gcd_eq_one]; refine Nat.dvd_one.mp ?_; rw [← hIq]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  simpa [Nat.sub_sub_self hle] using Nat.dvd_sub
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (k * q - I) q) k) (Nat.gcd_dvd_left _ _)

private lemma sin_nat_mul_pi_add (n : ℕ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi + x) = (-1 : ℝ) ^ n * Real.sin x := by
  rw [show (n : ℝ) * Real.pi + x = (n : ℝ) * Real.pi - (-x) by ring,
    sin_nat_mul_pi_sub, Real.sin_neg]; ring

/-- Exact matching of quantum dimensions $d_{(r, 1)}$ (`1 ≤ r < q`) between $\mathcal{M}(kq + I, q)$
and $\mathcal{M}(kq - I, q)$ (Eq. (25), `minimalmodelRGflow.tex:315`). -/
theorem qdim_firstRow_rg_invariant {k q I r : ℕ} (hk : 1 ≤ k) (hI1 : 1 ≤ I) (hIq : I < q)
    (hcop : Nat.Coprime I q) (hsub : 2 ≤ k * q - I) (hr1 : 1 ≤ r) (hrq : r < q) :
    qdim (p := k * q + I) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hrq) =
      qdim (p := k * q - I) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hrq) := by
  rw [qdim_firstRow (coprime_mul_add hcop) (by omega) (by omega) r hr1 hrq,
    qdim_firstRow (coprime_mul_sub (by omega) hcop) (by omega) (by omega) r hr1 hrq]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha (m : ℕ) : Real.pi * ((k * q + I : ℕ) : ℝ) / q * m =
      ((k * m : ℕ) : ℝ) * Real.pi + Real.pi * (I : ℝ) / q * m := by push_cast; field_simp [hq0]
  have hb (m : ℕ) : Real.pi * ((k * q - I : ℕ) : ℝ) / q * m =
      ((k * m : ℕ) : ℝ) * Real.pi - Real.pi * (I : ℝ) / q * m := by
    rw [Nat.cast_sub (by omega : I ≤ k * q)]; push_cast; field_simp [hq0]
  have ha1 := ha 1; have hb1 := hb 1; simp only [mul_one, Nat.cast_one] at ha1 hb1
  rw [ha r, hb r, ha1, hb1, sin_nat_mul_pi_add, sin_nat_mul_pi_add,
    sin_nat_mul_pi_sub, sin_nat_mul_pi_sub]
  have hsin1 : Real.sin (Real.pi * (I : ℝ) / q) ≠ 0 := by
    simpa using sin_pi_mul_coprime_ne_zero hcop (by omega : 1 ≤ 1) (by omega : 1 < q)
  have hp1 : (-1 : ℝ) ^ (k * r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp2 : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hsin1, hp1, hp2]

private lemma mod_two_mul_ne_zero_of_coprime {p q : ℕ} (hq : 3 ≤ q) (hc : Nat.Coprime p q) :
    p % (2 * q) ≠ 0 := by
  intro h0; have := Nat.le_of_dvd zero_lt_one
    (hc ▸ Nat.dvd_gcd (dvd_trans (dvd_mul_left q 2) (Nat.dvd_of_mod_eq_zero h0)) dvd_rfl); omega

private lemma zmod_eq_or_eq_neg_iff {p₁ p₂ q : ℕ} (hq : 3 ≤ q)
    (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) :
    (p₁ : ZMod (2 * q)) = (p₂ : ZMod (2 * q)) ∨ (p₁ : ZMod (2 * q)) = -(p₂ : ZMod (2 * q)) ↔
      p₁ % (2 * q) = p₂ % (2 * q) ∨ p₁ % (2 * q) + p₂ % (2 * q) = 2 * q := by
  have : NeZero (2 * q) := ⟨by omega⟩; constructor
  · rintro (h | h)
    · left; simpa [ZMod.val_natCast] using congrArg ZMod.val h
    · right
      have hd : 2 * q ∣ p₁ + p₂ := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [h]; ring)
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero
        (by rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hd)
      have := mod_two_mul_ne_zero_of_coprime hq hc1; have := mod_two_mul_ne_zero_of_coprime hq hc2
      have := Nat.mod_lt p₁ (by omega : 0 < 2 * q); have := Nat.mod_lt p₂ (by omega : 0 < 2 * q)
      rcases m with _ | _ | m <;> [(simp at hm; omega); simpa using hm; (exfalso; nlinarith)]
  · rintro (h | h)
    · left; rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, h]
    · right; rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h, Nat.mod_self])

private lemma cos_pi_mul_div_eq_zmod_iff {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    Real.cos (Real.pi * (a : ℝ) / q) = Real.cos (Real.pi * (b : ℝ) / q) ↔
      (a : ZMod (2 * q)) = (b : ZMod (2 * q)) ∨ (a : ZMod (2 * q)) = -(b : ZMod (2 * q)) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Real.cos_eq_cos_iff]; constructor
  · rintro ⟨k, h | h⟩
    · have hZ : (b : ℤ) = 2 * k * q + a := by
        exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero
          (by field_simp [hq0] at h ⊢; linarith) : (b : ℝ) = 2 * k * q + a)
      left; rw [← Int.cast_natCast a, ← Int.cast_natCast b, ZMod.intCast_eq_intCast_iff,
        Int.modEq_iff_dvd]; exact ⟨k, by push_cast; linarith⟩
    · have hZ : (b : ℤ) = 2 * k * q - a := by
        exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero
          (by field_simp [hq0] at h ⊢; linarith) : (b : ℝ) = 2 * k * q - a)
      right; rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact Int.natCast_dvd_natCast.mp ⟨k, by push_cast; linarith⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff a b (2 * q)).mp (by simpa using h) |>.dvd
      push_cast at hk; refine ⟨k, Or.inl ?_⟩
      have : (b : ℝ) = 2 * k * q + a := by exact_mod_cast (by linarith : (b : ℤ) = 2 * k * q + a)
      field_simp [hq0]; linarith
    · obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a + b) (2 * q)).mp
        (by push_cast; rw [h, neg_add_cancel])
      refine ⟨(k : ℤ), Or.inr ?_⟩
      have hZ : (a : ℤ) + b = 2 * q * k := by exact_mod_cast hk
      have hR : (b : ℝ) = 2 * ((k : ℤ) : ℝ) * q - a := by
        exact_mod_cast (by linarith : (b : ℤ) = 2 * (k : ℤ) * q - a)
      field_simp [hq0]; linarith

theorem qdim_two_one_eq_iff {p₁ p₂ q : ℕ} (hq : 3 ≤ q) (hp1 : 2 ≤ p₁) (hp2 : 2 ≤ p₂)
    (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) :
    qdim hp1 (by omega) (Primary.firstRow hp1 2 (by omega) hq) =
        qdim hp2 (by omega) (Primary.firstRow hp2 2 (by omega) hq) ↔
      p₁ % (2 * q) = p₂ % (2 * q) ∨ p₁ % (2 * q) + p₂ % (2 * q) = 2 * q := by
  rw [qdim_two_one hc1 hp1 hq, qdim_two_one hc2 hp2 hq,
    show (-2 * Real.cos (Real.pi * (p₁ : ℝ) / q) = -2 * Real.cos (Real.pi * (p₂ : ℝ) / q)) ↔
      (Real.cos (Real.pi * (p₁ : ℝ) / q) = Real.cos (Real.pi * (p₂ : ℝ) / q)) by
        constructor <;> intro h <;> linarith,
    cos_pi_mul_div_eq_zmod_iff (by omega), zmod_eq_or_eq_neg_iff hq hc1 hc2]

theorem qdim_two_one_distinct_on_Ico {q I₁ I₂ : ℕ} (hq : 3 ≤ q) (hI1 : 1 ≤ I₁) (hlt : I₁ < I₂)
    (hI2 : I₂ < q) (hc1 : Nat.Coprime I₁ q) (hc2 : Nat.Coprime I₂ q) :
    qdim (p := 2 * q + I₁) (by omega) (by omega) (Primary.firstRow (by omega) 2 (by omega) hq) ≠
      qdim (p := 2 * q + I₂) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) hq) := by
  intro heq; rw [qdim_two_one_eq_iff hq (by omega) (by omega) (coprime_mul_add hc1)
    (coprime_mul_add hc2)] at heq
  have hm (I : ℕ) (hI : I < 2 * q) : (2 * q + I) % (2 * q) = I := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hI]
  rw [hm I₁ (by omega), hm I₂ (by omega)] at heq; omega

theorem qdim_two_one_mem_classes {p q : ℕ} (hq : 3 ≤ q) (hp : 2 ≤ p) (hcop : Nat.Coprime p q) :
    ∃ I ∈ (Finset.Ico 1 q).filter (fun n ↦ Nat.Coprime n q),
      qdim hp (by omega) (Primary.firstRow hp 2 (by omega) hq) =
        qdim (p := 2 * q + I) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) hq) := by
  set r := p % (2 * q); set I := min r (2 * q - r)
  have hr_lt : r < 2 * q := Nat.mod_lt p (by omega)
  have hr_ne0 : r ≠ 0 := mod_two_mul_ne_zero_of_coprime hq hcop
  have hr_neq : r ≠ q := fun hrq ↦ by
    have hq_dvd : q ∣ p := ⟨2 * (p / (2 * q)) + 1, by
      have hdiv := Nat.div_add_mod p (2 * q)
      have hmod : p % (2 * q) = q := hrq
      rw [hmod] at hdiv; linarith⟩
    have := Nat.le_of_dvd zero_lt_one (hcop ▸ Nat.dvd_gcd hq_dvd dvd_rfl); omega
  have hr_cop : Nat.Coprime r q := (Nat.coprime_add_mul_right_left r q (2 * (p / (2 * q)))).mp
    (by rwa [add_comm, mul_right_comm, Nat.div_add_mod])
  have hI_cop : Nat.Coprime I q := by
    dsimp [I]; rcases le_total r (2 * q - r) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; exact coprime_mul_sub (k := 2) hr_lt.le hr_cop
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [I]; omega⟩, hI_cop⟩, ?_⟩
  rw [qdim_two_one_eq_iff hq hp (by omega) hcop (coprime_mul_add hI_cop),
    Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : I < 2 * q)]
  dsimp [I]; omega

/-- Euler's totient $\varphi(q)$ counts the distinct $d_{(2, 1)}$ RG-flow equivalence classes
at fixed `q ≥ 3` (`minimalmodelRGflow.tex:318`). -/
theorem card_qdim_two_one_classes {q : ℕ} (hq : 3 ≤ q) :
    (((Finset.Ico 1 q).filter (fun n ↦ Nat.Coprime n q)).image
        (fun I ↦ qdim (p := 2 * q + I) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) hq))).card = Nat.totient q := by
  rw [Finset.card_image_of_injOn]
  · rw [Nat.totient_eq_card_coprime]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; constructor
    · rintro ⟨⟨_, hx2⟩, hcop⟩; exact ⟨hx2, hcop.symm⟩
    · rintro ⟨hx2, hcop⟩; rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · rw [Nat.coprime_zero_right] at hcop; omega
      · exact ⟨⟨hx_pos, hx2⟩, hcop.symm⟩
  · intro I₁ h1 I₂ h2 heq; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h1 h2
    rcases lt_trichotomy I₁ I₂ with hlt | rfl | hgt
    · exact absurd heq (qdim_two_one_distinct_on_Ico hq h1.1.1 hlt h2.1.2 h1.2 h2.2)
    · rfl
    · exact absurd heq.symm (qdim_two_one_distinct_on_Ico hq h2.1.1 hgt h1.1.2 h2.2 h1.2)

/-! ### First-Row $SU(2)_{q-2}$ Subring and $L_{(2, 1)}$ Defect Spin Content -/

theorem fusionCoeff_firstRow_closed {p q : ℕ} (hp : 2 ≤ p) (_hq : 2 ≤ q)
    (r₁ r₂ : ℕ) (hr11 : 1 ≤ r₁) (hr1q : r₁ < q) (hr21 : 1 ≤ r₂) (hr2q : r₂ < q)
    (c : Primary p q) (hne : fusionCoeff (Primary.firstRow hp r₁ hr11 hr1q)
      (Primary.firstRow hp r₂ hr21 hr2q) c ≠ 0) :
    ∃ (r₃ : ℕ) (hr31 : 1 ≤ r₃) (hr3q : r₃ < q), c = Primary.firstRow hp r₃ hr31 hr3q := by
  induction c using Primary.ind with | h z =>
  rw [Primary.firstRow_def, Primary.firstRow_def] at hne
  let a : KacIdx p q := ⟨r₁, 1, hr11, hr1q, le_rfl, hp⟩
  let b : KacIdx p q := ⟨r₂, 1, hr21, hr2q, le_rfl, hp⟩
  have ext_w (w : KacIdx p q) (hw : rawFusion p q a b w = 1) (hzw : Primary.mk z = Primary.mk w) :
      ∃ (r₃ : ℕ) (hr31 : 1 ≤ r₃) (hr3q : r₃ < q),
        Primary.mk z = Primary.mk ⟨r₃, 1, hr31, hr3q, le_rfl, hp⟩ := by
    rw [rawFusion_eq_one_iff] at hw
    have hws : su2Channel p 1 1 w.s = 1 := hw.2
    rw [su2Channel_one_left 1 w.s le_rfl hp] at hws
    exact ⟨w.r, w.hr_pos, w.hr_lt, hzw ▸ congrArg Primary.mk
      (KacIdx.ext rfl (by by_contra h; simp [ne_comm.mp h] at hws))⟩
  rcases (fusionCoeff_ne_zero_iff_raw a b z).mp hne with hw | hw
  · simpa [Primary.firstRow_def] using ext_w z hw rfl
  · simpa [Primary.firstRow_def] using ext_w z.flip hw (Primary.mk_flip z).symm

theorem fusionCoeff_firstRow_eq_su2Channel {p q : ℕ} (hp : 3 ≤ p) (_hq : 2 ≤ q)
    (r₁ r₂ r₃ : ℕ) (hr11 : 1 ≤ r₁) (hr1q : r₁ < q) (hr21 : 1 ≤ r₂) (hr2q : r₂ < q)
    (hr31 : 1 ≤ r₃) (hr3q : r₃ < q) :
    fusionCoeff (Primary.firstRow (by omega : 2 ≤ p) r₁ hr11 hr1q)
        (Primary.firstRow (by omega : 2 ≤ p) r₂ hr21 hr2q)
        (Primary.firstRow (by omega : 2 ≤ p) r₃ hr31 hr3q) = su2Channel q r₁ r₂ r₃ := by
  rw [Primary.firstRow_def, Primary.firstRow_def, Primary.firstRow_def, fusionCoeff_mk,
    rawFusion_def, rawFusion_def]
  simp only [KacIdx.flip_r, KacIdx.flip_s]
  rw [su2Channel_one_left 1 1 le_rfl (by omega), su2Channel_one_left 1 (p - 1) le_rfl (by omega)]
  simp [show 1 ≠ p - 1 by omega]

/-- The first-row fusion ring $\{L_{(r, 1)} \mid 1 \le r < q\}$ realizes
`CategoryTheory.sl2Fusion (q - 2)` (`§3.1`). -/
theorem fusionCoeff_firstRow_eq_sl2Fusion {p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (r₁ r₂ r₃ : ℕ) (hr11 : 1 ≤ r₁) (hr1q : r₁ < q) (hr21 : 1 ≤ r₂) (hr2q : r₂ < q)
    (hr31 : 1 ≤ r₃) (hr3q : r₃ < q) :
    fusionCoeff (Primary.firstRow (by omega : 2 ≤ p) r₁ hr11 hr1q)
        (Primary.firstRow (by omega : 2 ≤ p) r₂ hr21 hr2q)
        (Primary.firstRow (by omega : 2 ≤ p) r₃ hr31 hr3q) =
      CategoryTheory.sl2Fusion (q - 2)
        ⟨r₁ - 1, by omega⟩ ⟨r₂ - 1, by omega⟩ ⟨r₃ - 1, by omega⟩ := by
  rw [fusionCoeff_firstRow_eq_su2Channel hp hq,
    su2Channel_eq_sl2Fusion hq r₁ r₂ r₃ hr11 hr1q hr21 hr2q hr31 hr3q]

/-- Sharp fusion multiplicity $N_{(s, m)(t, n)}^{(r, 1)}$ including the Kac-reflection
channel $m + n = p$ (`minimalmodelRGflow.tex:323`). -/
theorem fusionCoeff_mk_firstRow {p q : ℕ} (hp : 2 ≤ p) (_hq : 2 ≤ q)
    (s m t n r : ℕ) (hs1 : 1 ≤ s) (hsq : s < q) (hm1 : 1 ≤ m) (hmp : m < p)
    (ht1 : 1 ≤ t) (htq : t < q) (hn1 : 1 ≤ n) (hnp : n < p) (hr1 : 1 ≤ r) (hrq : r < q) :
    fusionCoeff (Primary.mk ⟨s, m, hs1, hsq, hm1, hmp⟩)
        (Primary.mk ⟨t, n, ht1, htq, hn1, hnp⟩) (Primary.firstRow hp r hr1 hrq) =
      (if m = n then su2Channel q s t r else 0) +
        (if m + n = p then su2Channel q s t (q - r) else 0) := by
  rw [Primary.firstRow_def, fusionCoeff_mk, rawFusion_def, rawFusion_def]
  simp only [KacIdx.flip_r, KacIdx.flip_s]
  rw [su2Channel_symm_out m n 1 hm1 hmp hn1 hnp le_rfl hp, su2Channel_comm p m 1 n,
    su2Channel_one_left m n hm1 hmp,
    su2Channel_symm_out m n (p - 1) hm1 hmp hn1 hnp (by omega) (by omega),
    su2Channel_comm p m (p - 1) n, su2Channel_q_sub_one hp m n hm1 hmp hn1 hnp]
  simp only [show (n = p - m) ↔ m + n = p by omega]; split_ifs <;> simp

private lemma spinContentHalf_firstRow_two_step {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q)
    (x y : KacIdx p q) (hs : x.s = y.s) (hsu2 : su2Channel q x.r y.r 2 = 1) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧
      (((kacWeight p q x.r x.s - kacWeight p q y.r y.s : ℚ) : AddCircle (1 / 2 : ℚ)) =
          (((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) ∨
        ((kacWeight p q x.r x.s - kacWeight p q y.r y.s : ℚ) : AddCircle (1 / 2 : ℚ)) =
          (-(((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ)) : AddCircle (1 / 2 : ℚ))) := by
  rw [su2Channel_eq_one_iff] at hsu2
  have := x.hr_pos; have := x.hr_lt; have := y.hr_pos; have := y.hr_lt
  rcases show y.r = x.r + 1 ∨ x.r = y.r + 1 by omega with hy | hx
  · refine ⟨x.r, x.hr_pos, by omega, Or.inr ?_⟩
    rw [← hs, hy, ← AddCircle.coe_neg, addCircle_half_coe_eq_iff]
    exact ⟨(x.s : ℤ), by rw [← neg_sub (kacWeight p q (x.r + 1) x.s),
      kacWeight_step_r p q x.r x.s (by omega) (by omega)]; push_cast; ring⟩
  · refine ⟨y.r, y.hr_pos, by omega, Or.inl ?_⟩
    rw [hs, hx, addCircle_half_coe_eq_iff]
    exact ⟨-(y.s : ℤ), by rw [kacWeight_step_r p q y.r y.s (by omega) (by omega)]; push_cast; ring⟩

/-- Spin content of $\mathcal{H}_{L_{(2, 1)}}$ modulo $\frac{1}{2}\mathbb{Z}$
(`AddCircle (1 / 2 : ℚ)`) in $\mathcal{M}(p, q)$ (`minimalmodelRGflow.tex:334`). -/
theorem spinContentHalf_firstRow_two {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    spinContentHalf (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) hq) =
      { u | ∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧
        (u = (((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) ∨
          u = (-(((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ)) : AddCircle (1 / 2 : ℚ))) } := by
  ext u; rw [mem_spinContentHalf_iff]; constructor
  · rintro ⟨c, d, hne, rfl⟩
    induction c using Primary.ind with | h x => induction d using Primary.ind with | h y =>
    rw [fusionCoeff_mk_firstRow (by omega) (by omega)] at hne
    have := su2Channel_le_one q x.r y.r 2; have := su2Channel_le_one q x.r y.r (q - 2)
    rcases (show (x.s = y.s ∧ su2Channel q x.r y.r 2 = 1) ∨
        (x.s + y.s = p ∧ su2Channel q x.r y.r (q - 2) = 1) by split_ifs at hne <;> omega) with
      ⟨hs, hsu2⟩ | ⟨hsum, hsu2⟩
    · rw [Primary.weight_mk, Primary.weight_mk]
      exact spinContentHalf_firstRow_two_step (by omega) hq x y hs hsu2
    · have hflip_r : su2Channel q x.r y.flip.r 2 = 1 := by
        rw [KacIdx.flip_r, su2Channel_comm, show (2 : ℕ) = q - (q - 2) by omega,
          su2Channel_flip_left_right y.r x.r (q - 2) y.hr_pos y.hr_lt
            x.hr_pos x.hr_lt (by omega) (by omega), su2Channel_comm]; exact hsu2
      rw [Primary.weight_mk, ← Primary.mk_flip y, Primary.weight_mk]
      exact spinContentHalf_firstRow_two_step (by omega) hq x y.flip
        (by rw [KacIdx.flip_s]; omega) hflip_r
  · rintro ⟨t, ht1, htq, rfl | rfl⟩
    · exact ⟨Primary.mk ⟨t + 1, 1, by omega, by omega, le_rfl, by omega⟩,
        Primary.mk ⟨t, 1, by omega, by omega, le_rfl, by omega⟩,
        by rw [fusionCoeff_mk_firstRow (by omega) (by omega)]; simp [show (1 : ℕ) + 1 ≠ p by omega,
          (su2Channel_eq_one_iff q (t + 1) t 2).mpr (by omega)],
        by rw [Primary.weight_mk, Primary.weight_mk, addCircle_half_coe_eq_iff]
           exact ⟨1, by rw [kacWeight_step_r p q t 1 (by omega) (by omega)]; push_cast; ring⟩⟩
    · exact ⟨Primary.mk ⟨t, 1, by omega, by omega, le_rfl, by omega⟩,
        Primary.mk ⟨t + 1, 1, by omega, by omega, le_rfl, by omega⟩,
        by rw [fusionCoeff_mk_firstRow (by omega) (by omega)]; simp [show (1 : ℕ) + 1 ≠ p by omega,
          (su2Channel_eq_one_iff q t (t + 1) 2).mpr (by omega)],
        by rw [Primary.weight_mk, Primary.weight_mk, ← AddCircle.coe_neg, addCircle_half_coe_eq_iff]
           exact ⟨-1, by rw [← neg_sub (kacWeight p q (t + 1) 1),
             kacWeight_step_r p q t 1 (by omega) (by omega)]; push_cast; ring⟩⟩

theorem spinContentHalf_firstRow_two_rg_eq {k q I : ℕ} (_hk : 1 ≤ k) (hI1 : 1 ≤ I) (_hIq : I < q)
    (hq : 3 ≤ q) (hsub : 3 ≤ k * q - I) :
    spinContentHalf (Primary.firstRow (p := k * q + I) (by omega) 2 (by omega) hq) =
      spinContentHalf (Primary.firstRow (p := k * q - I) (by omega) 2 (by omega) hq) := by
  rw [spinContentHalf_firstRow_two (p := k * q + I) (by omega) hq,
    spinContentHalf_firstRow_two (p := k * q - I) hsub hq]
  have hopp (t : ℕ) :
      ((((k * q + I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) =
        -((((k * q - I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ⟨(k * (1 + 2 * t) : ℕ), by
      rw [Nat.cast_sub (by omega : I ≤ k * q), zsmul_eq_mul]; push_cast; field_simp [hq0]; ring⟩
  ext u; simp only [Set.mem_ofPred_eq]; constructor <;>
    rintro ⟨t, ht1, htq, rfl | rfl⟩ <;> refine ⟨t, ht1, htq, ?_⟩
  · exact Or.inr (hopp t)
  · exact Or.inl (by rw [hopp t, neg_neg])
  · exact Or.inr (by rw [hopp t, neg_neg])
  · exact Or.inl (hopp t).symm

private lemma addCircle_div4q_eq_iff {q : ℕ} (hq : 0 < q) (a b : ℤ) :
    (((a : ℚ) / (4 * q) : ℚ) : AddCircle (1 / 2 : ℚ)) =
        (((b : ℚ) / (4 * q) : ℚ) : AddCircle (1 / 2 : ℚ)) ↔
      (a : ZMod (2 * q)) = (b : ZMod (2 * q)) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [addCircle_half_coe_eq_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]; constructor
  · rintro ⟨n, hn⟩; have hm := congrArg (· * (4 * (q : ℚ))) hn; field_simp [hq0] at hm
    exact ⟨-n, by exact_mod_cast (by linarith : (b : ℚ) - a = 2 * q * (-n))⟩
  · rintro ⟨n, hn⟩; refine ⟨-n, ?_⟩
    have hQ : (a : ℚ) - b = 2 * q * (-n : ℤ) := by
      exact_mod_cast (by push_cast at hn; linarith : (a : ℤ) - b = 2 * q * (-n))
    push_cast at hQ ⊢; field_simp [hq0]; linarith

private lemma int_mem_spinContentHalf_iff {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (x : ℤ) :
    (((x : ℚ) / (4 * q) : ℚ) : AddCircle (1 / 2 : ℚ)) ∈
        spinContentHalf (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) hq) ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧
        (x : ZMod (2 * q)) = (p : ZMod (2 * q)) * ((2 * t + 1 : ℕ) : ZMod (2 * q)) := by
  rw [spinContentHalf_firstRow_two hp hq]
  have ha (t : ℕ) : (p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) =
      ((((p * (2 * t + 1) : ℕ) : ℤ) : ℚ) / (4 * q)) := by push_cast; ring
  constructor
  · rintro ⟨t, ht1, htq, h | h⟩
    · rw [ha t, addCircle_div4q_eq_iff (by omega)] at h
      exact ⟨t, ht1, htq, by push_cast at h ⊢; exact h⟩
    · rw [← AddCircle.coe_neg, ha t, show -((((p * (2 * t + 1) : ℕ) : ℤ) : ℚ) / (4 * q)) =
          ((((-((p * (2 * t + 1) : ℕ) : ℤ) : ℤ) : ℚ) / (4 * q))) by push_cast; ring,
        addCircle_div4q_eq_iff (by omega)] at h
      refine ⟨q - 1 - t, by omega, by omega, ?_⟩
      have h2q : ((2 * (q - 1 - t) + 1 : ℕ) : ZMod (2 * q)) =
          -((2 * t + 1 : ℕ) : ZMod (2 * q)) := by
        rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add,
          show 2 * (q - 1 - t) + 1 + (2 * t + 1) = 2 * q by omega, ZMod.natCast_self]
      rw [h2q, mul_neg]; push_cast at h ⊢; exact h
  · rintro ⟨t, ht1, htq, ht⟩; refine ⟨t, ht1, htq, Or.inl ?_⟩
    rw [ha t, addCircle_div4q_eq_iff (by omega)]; push_cast at ht ⊢; exact ht

private lemma zmod_odd_mul_inj {p q : ℕ} (hq : 0 < q) (hc : Nat.Coprime p q)
    {t₁ t₂ : ℕ} (h1 : t₁ < q) (h2 : t₂ < q)
    (heq : (p : ZMod (2 * q)) * ((2 * t₁ + 1 : ℕ) : ZMod (2 * q)) =
      (p : ZMod (2 * q)) * ((2 * t₂ + 1 : ℕ) : ZMod (2 * q))) : t₁ = t₂ := by
  have : NeZero (2 * q) := ⟨by omega⟩
  have step {a b : ℕ} (ha : a < q) (hab : b ≤ a)
      (h : (p : ZMod (2 * q)) * ((2 * a + 1 : ℕ) : ZMod (2 * q)) =
        (p : ZMod (2 * q)) * ((2 * b + 1 : ℕ) : ZMod (2 * q))) : a = b := by
    have hd : 2 * q ∣ 2 * (p * (a - b)) := (ZMod.natCast_eq_zero_iff _ _).mp <| by
      rw [show 2 * (p * (a - b)) = p * (2 * a + 1) - p * (2 * b + 1) by
        rw [← Nat.mul_sub_left_distrib, show 2 * a + 1 - (2 * b + 1) = 2 * (a - b) by omega,
          mul_left_comm], Nat.cast_sub (Nat.mul_le_mul_left p (by omega)),
        Nat.cast_mul, Nat.cast_mul, h, sub_self]
    have := Nat.eq_zero_of_dvd_of_lt
      (hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left zero_lt_two hd)) (by omega)
    omega
  rcases le_total t₂ t₁ with h | h
  · exact step h1 h heq
  · exact (step h2 h heq.symm).symm

/-- The value $\frac{p}{4q} \pmod{\frac{1}{2}\mathbb{Z}}$ never lies in the defect spin content
of $\mathcal{H}_{L_{(2, 1)}}$ (`minimalmodelRGflow.tex:337`). -/
theorem quarter_p_div_q_notMem_spinContentHalf {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpq : Nat.Coprime p q) :
    (((p : ℚ) / q * (1 / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) ∉
      spinContentHalf (Primary.firstRow (by omega : 2 ≤ p) 2 (by omega) hq) := by
  rw [show (p : ℚ) / q * (1 / 4) = (((p : ℤ) : ℚ) / (4 * q)) by push_cast; ring,
    int_mem_spinContentHalf_iff hp hq]
  rintro ⟨t, ht1, htq, ht⟩
  have := zmod_odd_mul_inj (by omega) hpq (t₁ := 0) (t₂ := t) (by omega) (by omega)
    (by simpa [Int.cast_natCast] using ht)
  omega

private lemma zmod_spin_dichotomy {p q : ℕ} (hq : 3 ≤ q) (hc : Nat.Coprime p q)
    (z : ZMod (2 * q)) (hpar : z.val % 2 = p % 2)
    (hnot : ¬ ∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧
      z = (p : ZMod (2 * q)) * ((2 * t + 1 : ℕ) : ZMod (2 * q))) :
    z = (p : ZMod (2 * q)) ∨ z = -(p : ZMod (2 * q)) := by
  have : NeZero (2 * q) := ⟨by omega⟩
  let f : Fin q → ZMod (2 * q) := fun t ↦ (p : ZMod (2 * q)) * ((2 * t.1 + 1 : ℕ) : ZMod (2 * q))
  let A : Finset (ZMod (2 * q)) := Finset.univ.filter (fun w ↦ w.val % 2 = p % 2)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    Fin.ext (zmod_odd_mul_inj (by omega) hc t₁.2 t₂.2 h)
  have hf_sub : Finset.univ.image f ⊆ A := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change ((p : ZMod (2 * q)) * ((2 * t.1 + 1 : ℕ) : ZMod (2 * q))).val % 2 = p % 2
    rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q),
      Nat.mul_mod, show (2 * t.1 + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  have hA_card : A.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    calc A.card ≤ (Finset.range q).card :=
          Finset.card_le_card_of_injOn (fun w ↦ w.val / 2)
            (fun w _ ↦ Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (ZMod.val_lt w)))
            (fun w₁ hw1 w₂ hw2 hdiv ↦ by
              dsimp only at hdiv; rw [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
              exact ZMod.val_injective _ (by omega))
      _ = q := Finset.card_range q
  have hz_mem : z ∈ Finset.univ.image f := by
    rw [Finset.eq_of_subset_of_card_le hf_sub hA_card]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩
  rcases Finset.mem_image.mp hz_mem with ⟨t, _, ht⟩
  rcases show t.1 = 0 ∨ t.1 = q - 1 ∨ (1 ≤ t.1 ∧ t.1 ≤ q - 2) by omega with h0 | hq1 | ⟨h1, h2⟩
  · left; simpa [f, h0] using ht.symm
  · right; rw [← ht]; dsimp [f]; rw [hq1, ← add_eq_zero_iff_eq_neg, ← mul_add_one,
      ← Nat.cast_add_one, show 2 * (q - 1) + 1 + 1 = 2 * q by omega, ZMod.natCast_self, mul_zero]
  · exact absurd ⟨t.1, h1, h2, ht.symm⟩ hnot

theorem spinContentHalf_firstRow_two_eq_iff {p₁ p₂ q : ℕ} (hp1 : 3 ≤ p₁) (hp2 : 3 ≤ p₂)
    (hq : 3 ≤ q) (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) :
    spinContentHalf (Primary.firstRow (by omega : 2 ≤ p₁) 2 (by omega) hq) =
        spinContentHalf (Primary.firstRow (by omega : 2 ≤ p₂) 2 (by omega) hq) ↔
      p₁ % (2 * q) = p₂ % (2 * q) ∨ p₁ % (2 * q) + p₂ % (2 * q) = 2 * q := by
  have : NeZero (2 * q) := ⟨by omega⟩
  rw [← zmod_eq_or_eq_neg_iff hq hc1 hc2]; constructor
  · intro heq
    have hmem : (((((p₁ * 3 : ℕ) : ℤ) : ℚ) / (4 * q) : ℚ) : AddCircle (1 / 2 : ℚ)) ∈
        spinContentHalf (Primary.firstRow (by omega : 2 ≤ p₁) 2 (by omega) hq) := by
      rw [int_mem_spinContentHalf_iff hp1 hq]; exact ⟨1, le_rfl, by omega, by push_cast; rfl⟩
    rw [heq, int_mem_spinContentHalf_iff hp2 hq] at hmem; rcases hmem with ⟨t, _, _, ht⟩
    have hpar : (p₁ : ZMod (2 * q)).val % 2 = p₂ % 2 := by
      have h3 := congrArg (fun x : ZMod (2 * q) ↦ x.val % 2)
        (show ((p₁ * 3 : ℕ) : ZMod (2 * q)) = ((p₂ * (2 * t + 1) : ℕ) : ZMod (2 * q)) by
          simpa [Int.cast_natCast] using ht)
      simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)] at h3
      rw [Nat.mul_mod, show 3 % 2 = 1 by decide, Nat.mul_mod p₂,
        show (2 * t + 1) % 2 = 1 by omega] at h3
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 q)]; omega
    have hnot : ((((p₁ : ℤ) : ℚ) / (4 * q) : ℚ) : AddCircle (1 / 2 : ℚ)) ∉
        spinContentHalf (Primary.firstRow (by omega : 2 ≤ p₁) 2 (by omega) hq) := by
      rw [int_mem_spinContentHalf_iff hp1 hq, Int.cast_natCast]
      rintro ⟨u, hu1, huq, hu⟩
      have := zmod_odd_mul_inj (by omega) hc1 (t₁ := 0) (t₂ := u) (by omega) (by omega)
        (by simpa using hu)
      omega
    rw [heq, int_mem_spinContentHalf_iff hp2 hq, Int.cast_natCast] at hnot
    exact zmod_spin_dichotomy hq hc2 (p₁ : ZMod (2 * q)) hpar hnot
  · intro hz
    have hsub (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b)
        (hab : (a : ZMod (2 * q)) = b ∨ (a : ZMod (2 * q)) = -b) :
        spinContentHalf (Primary.firstRow (by omega : 2 ≤ a) 2 (by omega) hq) ⊆
          spinContentHalf (Primary.firstRow (by omega : 2 ≤ b) 2 (by omega) hq) := by
      have hq_nat (n : ℕ) (t : ℕ) : (n : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) =
          ((((n * (2 * t + 1) : ℕ) : ℤ) : ℚ) / (4 * q)) := by push_cast; ring
      have hq_neg (n : ℕ) (t : ℕ) : -((n : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4)) =
          (((-((n * (2 * t + 1) : ℕ) : ℤ) : ℤ) : ℚ) / (4 * q)) := by push_cast; ring
      have hpt (t : ℕ) :
          (((a : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) =
            (((b : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) ∨
          (((a : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) =
            -(((b : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) : ℚ) : AddCircle (1 / 2 : ℚ)) := by
        rcases hab with h | h
        · left; rw [hq_nat a t, hq_nat b t, addCircle_div4q_eq_iff (by omega)]
          push_cast; rw [h]
        · right; rw [← AddCircle.coe_neg, hq_nat a t, hq_neg b t,
            addCircle_div4q_eq_iff (by omega)]
          push_cast; rw [h]; ring
      rw [spinContentHalf_firstRow_two ha hq, spinContentHalf_firstRow_two hb hq]
      rintro u ⟨t, ht1, htq, rfl | rfl⟩ <;> refine ⟨t, ht1, htq, ?_⟩
      · exact hpt t
      · rcases hpt t with h1 | h1
        · exact Or.inr (by rw [h1])
        · exact Or.inl (by rw [h1, neg_neg])
    exact Set.Subset.antisymm (hsub p₁ p₂ hp1 hp2 hz)
      (hsub p₂ p₁ hp2 hp1 (hz.imp Eq.symm (fun h ↦ by rw [h, neg_neg])))

/-- Spin content of $\mathcal{H}_{L_{(2, 1)}}$ modulo $\mathbb{Z}$ (`AddCircle (1 : ℚ)`) in
$\mathcal{M}(p, q)$ (`minimalmodelRGflow.tex:334`). -/
theorem spinContent_firstRow_two {p q : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    spinContent (Primary.firstRow hp 2 (by omega) hq) =
      { u : AddCircle (1 : ℚ) | ∃ t m : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
        (u = (((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2 : ℚ) :
            AddCircle (1 : ℚ)) ∨
          u = (-(((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2 : ℚ)) :
            AddCircle (1 : ℚ))) } := by
  ext u; rw [mem_spinContent_iff]; constructor
  · rintro ⟨c, d, hne, rfl⟩
    induction c using Primary.ind with | h x => induction d using Primary.ind with | h y =>
    rw [fusionCoeff_mk_firstRow hp (by omega)] at hne
    have := su2Channel_le_one q x.r y.r 2; have := su2Channel_le_one q x.r y.r (q - 2)
    have step (y' : KacIdx p q) (hs : x.s = y'.s) (hsu2 : su2Channel q x.r y'.r 2 = 1) :
        ∃ t m : ℕ, 1 ≤ t ∧ t ≤ q - 2 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
          ((((Primary.mk x).weight - (Primary.mk y').weight : ℚ) : AddCircle (1 : ℚ)) =
              (((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) ∨
            (((Primary.mk x).weight - (Primary.mk y').weight : ℚ) : AddCircle (1 : ℚ)) =
              (-(((p : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2 : ℚ)) :
                AddCircle (1 : ℚ))) := by
      rw [su2Channel_eq_one_iff] at hsu2
      have := x.hr_pos; have := x.hr_lt; have := y'.hr_pos; have := y'.hr_lt
      have := x.hs_pos; have := x.hs_lt
      rcases show y'.r = x.r + 1 ∨ x.r = y'.r + 1 by omega with hy | hx
      · refine ⟨x.r, x.s, x.hr_pos, by omega, ‹_›, by omega, Or.inr ?_⟩
        rw [Primary.weight_mk, Primary.weight_mk, ← hs, hy, ← AddCircle.coe_neg]; congr 1
        rw [← neg_sub (kacWeight p q (x.r + 1) x.s),
          kacWeight_step_r p q x.r x.s (by omega) (by omega)]
        ring
      · refine ⟨y'.r, x.s, y'.hr_pos, by omega, ‹_›, by omega, Or.inl ?_⟩
        rw [Primary.weight_mk, Primary.weight_mk, ← hs, hx]; congr 1
        rw [kacWeight_step_r p q y'.r x.s (by omega) (by omega)]; ring
    rcases (show (x.s = y.s ∧ su2Channel q x.r y.r 2 = 1) ∨
        (x.s + y.s = p ∧ su2Channel q x.r y.r (q - 2) = 1) by split_ifs at hne <;> omega) with
      ⟨hs, hsu2⟩ | ⟨hsum, hsu2⟩
    · simpa [Set.mem_ofPred_eq] using step y hs hsu2
    · have hflip_r : su2Channel q x.r y.flip.r 2 = 1 := by
        rw [KacIdx.flip_r, su2Channel_comm, show (2 : ℕ) = q - (q - 2) by omega,
          su2Channel_flip_left_right y.r x.r (q - 2) y.hr_pos y.hr_lt
            x.hr_pos x.hr_lt (by omega) (by omega), su2Channel_comm]
        exact hsu2
      simpa [Set.mem_ofPred_eq, Primary.mk_flip] using
        step y.flip (by rw [KacIdx.flip_s]; omega) hflip_r
  · rintro ⟨t, m, ht1, htq, hm1, hmp, h | h⟩
    · let a : KacIdx p q := ⟨t + 1, m, by omega, by omega, hm1, by omega⟩
      let b : KacIdx p q := ⟨t, m, by omega, by omega, hm1, by omega⟩
      refine ⟨Primary.mk a, Primary.mk b, ?_, ?_⟩
      · rw [fusionCoeff_mk_firstRow hp (by omega)]
        have hch : su2Channel q (t + 1) t 2 = 1 :=
          (su2Channel_eq_one_iff q (t + 1) t 2).mpr (by omega)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), hch]; omega
      · rw [h, Primary.weight_mk, Primary.weight_mk]; congr 1
        rw [kacWeight_step_r p q t m (by omega) (by omega)]; ring
    · let a : KacIdx p q := ⟨t, m, by omega, by omega, hm1, by omega⟩
      let b : KacIdx p q := ⟨t + 1, m, by omega, by omega, hm1, by omega⟩
      refine ⟨Primary.mk a, Primary.mk b, ?_, ?_⟩
      · rw [fusionCoeff_mk_firstRow hp (by omega)]
        have hch : su2Channel q t (t + 1) 2 = 1 :=
          (su2Channel_eq_one_iff q t (t + 1) 2).mpr (by omega)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), hch]; omega
      · rw [h, Primary.weight_mk, Primary.weight_mk, ← AddCircle.coe_neg]; congr 1
        rw [← neg_sub (kacWeight p q (t + 1) m), kacWeight_step_r p q t m (by omega) (by omega)]
        ring

private lemma rg_spin_opp_mod_one {k q I t m m' : ℕ} (hq : 0 < q) (hle : I ≤ k * q)
    (hpar : (k * (1 + 2 * t) + m + m') % 2 = 0) :
    ((((k * q - I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2 : ℚ) :
        AddCircle (1 : ℚ)) =
      -((((k * q + I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m' : ℚ) / 2 : ℚ) :
        AddCircle (1 : ℚ)) := by
  rw [← AddCircle.coe_neg, addCircle_one_coe_eq_iff]
  set S : ℕ := k * (1 + 2 * t) + m + m'
  refine ⟨(S / 2 : ℕ) - (m + m' : ℤ), ?_⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc (((k * q - I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m : ℚ) / 2) -
        -(((k * q + I : ℕ) : ℚ) / q * ((1 + 2 * (t : ℚ)) / 4) - (m' : ℚ) / 2)
      = (2 * (k : ℚ)) * ((1 + 2 * (t : ℚ)) / 4) - ((m : ℚ) + m') / 2 := by
          rw [Nat.cast_sub hle]; push_cast; field_simp [hq0]; ring
    _ = ((k : ℚ) * (1 + 2 * (t : ℚ)) - ((m : ℚ) + m')) / 2 := by ring
    _ = ((((S / 2 : ℕ) : ℤ) - (m + m' : ℤ) : ℤ) : ℚ) := by
          have hdiv : (S : ℚ) = 2 * ((S / 2 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : S = 2 * (S / 2))
          have hS : (S : ℚ) = k * (1 + 2 * t) + m + m' := by dsimp [S]; push_cast; ring
          simp only [Int.cast_sub, Int.cast_natCast, Int.cast_add]; linarith

/-- Under an integer-$k$ flow $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$
(`1 ≤ k`, `1 ≤ I`, `3 ≤ q`, `2 ≤ k * q - I`), the IR spin content of $\mathcal{H}_{L_{(2, 1)}}$
modulo $\mathbb{Z}$ is contained in the UV spin content (`minimalmodelRGflow.tex:334`). -/
theorem spinContent_firstRow_two_rg_subset {k q I : ℕ} (_hk : 1 ≤ k) (hI1 : 1 ≤ I) (hq : 3 ≤ q)
    (hsub : 2 ≤ k * q - I) :
    spinContent (Primary.firstRow (p := k * q - I) hsub 2 (by omega) hq) ⊆
      spinContent (Primary.firstRow (p := k * q + I) (by omega) 2 (by omega) hq) := by
  rw [spinContent_firstRow_two hsub hq, spinContent_firstRow_two (by omega) hq]
  rintro u ⟨t, m, ht1, htq, hm1, hmp, hu⟩
  refine ⟨t, if Even k then m else m + 1, ht1, htq,
    by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  have hpar : (k * (1 + 2 * t) + m + (if Even k then m else m + 1)) % 2 = 0 := by
    have hk2 : k * (1 + 2 * t) = k + 2 * (k * t) := by ring
    rw [hk2]
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · simp only [hk_ev, ↓reduceIte]; rcases hk_ev with ⟨a, rfl⟩; omega
    · simp only [Nat.not_even_iff_odd.mpr hk_odd, ↓reduceIte]; rcases hk_odd with ⟨a, rfl⟩; omega
  have hopp := rg_spin_opp_mod_one (k := k) (q := q) (I := I) (by omega) (by omega) hpar
  rcases hu with rfl | rfl
  · exact Or.inr hopp
  · exact Or.inl (by rw [hopp, neg_neg])

/-- When the IR minimal model satisfies $kq - I \ge 3$ (`1 ≤ k`, `1 ≤ I`), the spin content of
$\mathcal{H}_{L_{(2, 1)}}$ modulo $\mathbb{Z}$ matches identically between UV and IR
(`minimalmodelRGflow.tex:334`). -/
theorem spinContent_firstRow_two_rg_eq {k q I : ℕ} (hk : 1 ≤ k) (hI1 : 1 ≤ I) (hq : 3 ≤ q)
    (hsub : 3 ≤ k * q - I) :
    spinContent (Primary.firstRow (p := k * q + I) (by omega) 2 (by omega) hq) =
      spinContent (Primary.firstRow (p := k * q - I) (by omega) 2 (by omega) hq) := by
  refine Set.Subset.antisymm ?_ (spinContent_firstRow_two_rg_subset hk hI1 hq (by omega))
  rw [spinContent_firstRow_two (by omega) hq, spinContent_firstRow_two (by omega) hq]
  rintro u ⟨t, m', ht1, htq, hm1, hmp, hu⟩
  refine ⟨t, if (k + m') % 2 = 0 then 2 else 1, ht1, htq,
    by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  have hpar : (k * (1 + 2 * t) + (if (k + m') % 2 = 0 then 2 else 1) + m') % 2 = 0 := by
    have hk2 : k * (1 + 2 * t) = k + 2 * (k * t) := by ring
    rw [hk2]; split_ifs <;> omega
  have hopp := rg_spin_opp_mod_one (k := k) (q := q) (I := I) (by omega) (by omega) hpar
  rcases hu with rfl | rfl
  · exact Or.inr (by rw [hopp, neg_neg])
  · exact Or.inl (by rw [hopp])

/-! ### UV vs IR Direction: $c_{\mathrm{eff}}$, Relevant Singlets, and $I$-Monotonicity -/

/-- Effective central charge decreases along $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$
(`§3.1`, `minimalmodelRGflow.tex:339`). -/
theorem effCentralCharge_uv_gt_ir {k q I : ℕ} (_hk : 1 ≤ k) (hI : 1 ≤ I) (hq : 0 < q)
    (hsub : 1 ≤ k * q - I) : effCentralCharge (k * q - I) q < effCentralCharge (k * q + I) q :=
  effCentralCharge_strictMono_left (by omega) hq (by omega)

theorem kacWeight_firstCol_odd_lt_one_iff {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) :
    kacWeight p q 1 (2 * l + 1) < 1 ↔ l * q < p := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
  have hid : 1 - kacWeight p q 1 (2 * l + 1) = ((l + 1 : ℚ) * ((p : ℚ) - l * q)) / p := by
    rw [kacWeight_one_sub_one_sq p q (2 * l + 1) hp hq]; push_cast; field_simp [hp0.ne']; ring
  rw [← sub_pos, hid, div_pos_iff_of_pos_right hp0,
    mul_pos_iff_of_pos_left (by positivity), sub_pos]
  exact_mod_cast Iff.rfl

/-- Primary operator $\phi_b$ that commutes with all first-row topological defect lines
$\{L_{(r, 1)} \mid 1 \le r < q\}$. -/
def IsSinglet {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (b : Primary p q) : Prop :=
  ∀ r (hr1 : 1 ≤ r) (hrq : r < q), CommutesWithPrimary hp hq (Primary.firstRow hp r hr1 hrq) b

theorem IsSinglet_def {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (b : Primary p q) :
    IsSinglet hp hq b ↔ ∀ r (hr1 : 1 ≤ r) (hrq : r < q),
      CommutesWithPrimary hp hq (Primary.firstRow hp r hr1 hrq) b := by
  unfold IsSinglet; rfl

/-- Classification of singlets (`minimalmodelRGflow.tex:228-230`, `308`): a primary $\phi_b$
commutes with all $L_{(r, 1)}$ ($1 \le r < q$) iff $b = \phi_{(1, 2l+1)}$ with $2l + 1 < p$. -/
theorem isSinglet_iff_exists_firstCol_odd {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) (b : Primary p q) :
    IsSinglet hp (by omega) b ↔
      ∃ (l : ℕ) (hl : 2 * l + 1 < p),
        b = Primary.firstCol (by omega) (2 * l + 1) (by omega) hl := by
  constructor
  · intro hb; induction b using Primary.ind with | h x =>
    have hvac (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
        verlindeAction hp (by omega) (Primary.firstRow hp r hr1 hrq) (Primary.mk x) =
          qdim hp (by omega) (Primary.firstRow hp r hr1 hrq) := by
      have hv := hb r hr1 hrq (Primary.vac hp (by omega)) (Primary.mk x)
      rw [fusionCoeff_vac_right hpq hp (by omega)] at hv
      simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
      rw [hv, verlindeAction_def, ← qdim_eq_div]
    have h2 := hvac 2 (by omega) hq
    rw [verlindeAction_firstRow_two_mk hpq hp hq x, qdim_two_one hpq hp hq] at h2
    have hsq : Real.cos (Real.pi * (p : ℝ) / q * x.r) ^ 2 =
        Real.cos (Real.pi * (p : ℝ) / q) ^ 2 := by
      have hpow : ((-1 : ℝ) ^ x.s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [congrArg (· ^ 2) (by linarith :
        (-1 : ℝ) ^ x.s * Real.cos (Real.pi * (p : ℝ) / q * x.r) = -Real.cos (Real.pi * p / q))]
    have hcos2 : Real.cos (Real.pi * ((2 * p * x.r : ℕ) : ℝ) / q) =
        Real.cos (Real.pi * ((2 * p : ℕ) : ℝ) / q) := by
      rw [show Real.pi * ((2 * p * x.r : ℕ) : ℝ) / q = 2 * (Real.pi * p / q * x.r) by
          push_cast; ring,
        show Real.pi * ((2 * p : ℕ) : ℝ) / q = 2 * (Real.pi * p / q) by push_cast; ring,
        Real.cos_two_mul, Real.cos_two_mul, hsq]
    rw [cos_pi_mul_div_eq_zmod_iff (by omega)] at hcos2
    have : NeZero (2 * q) := ⟨by omega⟩
    have hxr : x.r = 1 ∨ x.r = q - 1 := by
      have hxlt := x.hr_lt; have hxpos := x.hr_pos
      rcases hcos2 with h | h
      · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff (2 * p * x.r) (2 * p) (2 * q)).mp
          (by simpa using h) |>.dvd
        have hZ : ((p * (x.r - 1) : ℕ) : ℤ) = (q : ℤ) * (-k) := by
          rw [Nat.cast_mul, Nat.cast_sub hxpos]; push_cast at hk ⊢; linarith
        have := Nat.eq_zero_of_dvd_of_lt
          (hpq.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨-k, hZ⟩)) (by omega)
        left; omega
      · obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (2 * p * x.r + 2 * p) (2 * q)).mp
          (by rw [Nat.cast_add, h, neg_add_cancel])
        have hZ : ((p * (x.r + 1) : ℕ) : ℤ) = (q : ℤ) * k := by
          have hkZ : (2 * p * x.r + 2 * p : ℤ) = 2 * q * k := by exact_mod_cast hk
          push_cast; linarith
        have := Nat.le_of_dvd (by omega)
          (hpq.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨k, hZ⟩))
        right; omega
    let y : KacIdx p q := if x.r = 1 then x else x.flip
    have hy_r : y.r = 1 := by
      dsimp [y]; split_ifs with h1
      · exact h1
      · simp only [KacIdx.flip_r]; have := x.hr_lt; omega
    have hxy : Primary.mk x = Primary.mk y := by dsimp [y]; split_ifs <;> simp
    have hfc : Primary.mk y = Primary.firstCol (by omega) y.s y.hs_pos y.hs_lt := by
      rw [Primary.firstCol_def]; congr 1; exact KacIdx.ext hy_r rfl
    rcases (firstCol_commutes_vac_iff_odd hpq hp hq y.s y.hs_pos y.hs_lt).mp
        (fun r hr1 hrq ↦ by rw [← hfc, ← hxy]; exact hvac r hr1 hrq) with ⟨l, hl⟩
    refine ⟨l, by have := y.hs_lt; omega, ?_⟩
    rw [hxy, hfc, Primary.firstCol_def]; congr 1; exact KacIdx.ext rfl hl
  · rintro ⟨l, hl, rfl⟩ r hr1 hrq
    exact commutesWithPrimary_firstRow_firstCol_odd hpq hp (by omega) r hr1 hrq l hl

/-- Checking commutation of a primary operator $\phi_b$ with all $L_{(r, 1)}$ on the vacuum state
alone already implies full `IsSinglet` commutation on every primary state (Section 2.3). -/
theorem isSinglet_iff_commutes_vac {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) (b : Primary p q) :
    IsSinglet hp (by omega) b ↔
      ∀ r (hr1 : 1 ≤ r) (hrq : r < q) (v : Primary p q),
        (fusionCoeff b (Primary.vac hp (by omega)) v : ℝ) *
            verlindeAction hp (by omega) (Primary.firstRow hp r hr1 hrq) v =
          verlindeAction hp (by omega) (Primary.firstRow hp r hr1 hrq)
              (Primary.vac hp (by omega)) *
            (fusionCoeff b (Primary.vac hp (by omega)) v : ℝ) := by
  constructor
  · intro hb r hr1 hrq v
    exact hb r hr1 hrq (Primary.vac hp (by omega)) v
  · intro hvac
    rw [isSinglet_iff_exists_firstCol_odd hpq hp hq]
    induction b using Primary.ind with | h x =>
    have hact : ∀ r (hr1 : 1 ≤ r) (hrq : r < q),
        verlindeAction hp (by omega) (Primary.firstRow hp r hr1 hrq) (Primary.mk x) =
          qdim hp (by omega) (Primary.firstRow hp r hr1 hrq) := by
      intro r hr1 hrq
      have hv := hvac r hr1 hrq (Primary.mk x)
      rw [fusionCoeff_vac_right hpq hp (by omega)] at hv
      simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
      rw [hv, verlindeAction_def, ← qdim_eq_div]
    have h2 := hact 2 (by omega) hq
    rw [verlindeAction_firstRow_two_mk hpq hp hq x, qdim_two_one hpq hp hq] at h2
    have hsq : Real.cos (Real.pi * (p : ℝ) / q * x.r) ^ 2 =
        Real.cos (Real.pi * (p : ℝ) / q) ^ 2 := by
      have hpow : ((-1 : ℝ) ^ x.s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [congrArg (· ^ 2) (by linarith :
        (-1 : ℝ) ^ x.s * Real.cos (Real.pi * (p : ℝ) / q * x.r) = -Real.cos (Real.pi * p / q))]
    have hcos2 : Real.cos (Real.pi * ((2 * p * x.r : ℕ) : ℝ) / q) =
        Real.cos (Real.pi * ((2 * p : ℕ) : ℝ) / q) := by
      rw [show Real.pi * ((2 * p * x.r : ℕ) : ℝ) / q = 2 * (Real.pi * p / q * x.r) by
          push_cast; ring,
        show Real.pi * ((2 * p : ℕ) : ℝ) / q = 2 * (Real.pi * p / q) by push_cast; ring,
        Real.cos_two_mul, Real.cos_two_mul, hsq]
    rw [cos_pi_mul_div_eq_zmod_iff (by omega)] at hcos2
    have : NeZero (2 * q) := ⟨by omega⟩
    have hxr : x.r = 1 ∨ x.r = q - 1 := by
      have hxlt := x.hr_lt; have hxpos := x.hr_pos
      rcases hcos2 with h | h
      · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff (2 * p * x.r) (2 * p) (2 * q)).mp
          (by simpa using h) |>.dvd
        have hZ : ((p * (x.r - 1) : ℕ) : ℤ) = (q : ℤ) * (-k) := by
          rw [Nat.cast_mul, Nat.cast_sub hxpos]; push_cast at hk ⊢; linarith
        have := Nat.eq_zero_of_dvd_of_lt
          (hpq.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨-k, hZ⟩)) (by omega)
        left; omega
      · obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (2 * p * x.r + 2 * p) (2 * q)).mp
          (by rw [Nat.cast_add, h, neg_add_cancel])
        have hZ : ((p * (x.r + 1) : ℕ) : ℤ) = (q : ℤ) * k := by
          have hkZ : (2 * p * x.r + 2 * p : ℤ) = 2 * q * k := by exact_mod_cast hk
          push_cast; linarith
        have := Nat.le_of_dvd (by omega)
          (hpq.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨k, hZ⟩))
        right; omega
    let y : KacIdx p q := if x.r = 1 then x else x.flip
    have hy_r : y.r = 1 := by
      dsimp [y]; split_ifs with h1
      · exact h1
      · simp only [KacIdx.flip_r]; have := x.hr_lt; omega
    have hxy : Primary.mk x = Primary.mk y := by dsimp [y]; split_ifs <;> simp
    have hfc : Primary.mk y = Primary.firstCol (by omega) y.s y.hs_pos y.hs_lt := by
      rw [Primary.firstCol_def]; congr 1; exact KacIdx.ext hy_r rfl
    rcases (firstCol_commutes_vac_iff_odd hpq hp hq y.s y.hs_pos y.hs_lt).mp
        (fun r hr1 hrq ↦ by rw [← hfc, ← hxy]; exact hact r hr1 hrq) with ⟨l, hl⟩
    refine ⟨l, by have := y.hs_lt; omega, ?_⟩
    rw [hxy, hfc, Primary.firstCol_def]; congr 1; exact KacIdx.ext rfl hl

/-- In $\mathcal{M}(kq + I, q)$ with $k \ge 1$ and $1 \le I < q$, $\phi_{(1, 2k+1)}$ has
$0 < h_{1, 2k+1} < 1$, every lower odd-column singlet $l < k$ satisfies $h_{1, 2l+1} \le 0 <
h_{1, 2k+1}$, and every higher odd-column singlet $l > k$ is irrelevant ($h_{1, 2l+1} > 1$). -/
theorem kacWeight_firstCol_odd_leastRelevant {k q I : ℕ} (hk : 1 ≤ k) (hI1 : 1 ≤ I) (hIq : I < q) :
    (0 < kacWeight (k * q + I) q 1 (2 * k + 1) ∧
      kacWeight (k * q + I) q 1 (2 * k + 1) < 1) ∧
      (∀ l : ℕ, l < k →
        kacWeight (k * q + I) q 1 (2 * l + 1) ≤ 0 ∧
        kacWeight (k * q + I) q 1 (2 * l + 1) < kacWeight (k * q + I) q 1 (2 * k + 1)) ∧
      (∀ l : ℕ, k < l → 1 < kacWeight (k * q + I) q 1 (2 * l + 1)) := by
  have hp : 0 < k * q + I := by nlinarith
  have hq : 0 < q := by omega
  have hpQ : (0 : ℚ) < (k : ℚ) * q + I := by exact_mod_cast hp
  have hid (l : ℕ) :
      kacWeight (k * q + I) q 1 (2 * l + 1) =
        ((l : ℚ) * (((l : ℚ) + 1 - k) * q - I)) / ((k : ℚ) * q + I) := by
    rw [kacWeight_one_sub_one_sq (k * q + I) q (2 * l + 1) hp hq]
    push_cast; field_simp [hpQ.ne']; ring
  have hkpos : 0 < kacWeight (k * q + I) q 1 (2 * k + 1) := by
    rw [hid k]
    have hnum : (0 : ℚ) < (k : ℚ) * (((k : ℚ) + 1 - k) * q - I) := by
      have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
      have hqI : (0 : ℚ) < (q : ℚ) - I := sub_pos.mpr (by exact_mod_cast hIq)
      have heq : ((k : ℚ) + 1 - k) * q - I = (q : ℚ) - I := by ring
      rw [heq]; exact mul_pos hkQ hqI
    exact div_pos hnum hpQ
  have hklt : kacWeight (k * q + I) q 1 (2 * k + 1) < 1 := by
    rw [kacWeight_firstCol_odd_lt_one_iff hp hq]; omega
  refine ⟨⟨hkpos, hklt⟩, ?_, ?_⟩
  · intro l hl
    have hl_le : kacWeight (k * q + I) q 1 (2 * l + 1) ≤ 0 := by
      rw [hid l]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
        hpQ.le
      have hl1 : (l : ℚ) + 1 ≤ k := by exact_mod_cast hl
      have hq0 : (0 : ℚ) ≤ q := by positivity
      have hI0 : (0 : ℚ) < I := by exact_mod_cast hI1
      nlinarith
    exact ⟨hl_le, lt_of_le_of_lt hl_le hkpos⟩
  · intro l hl
    rw [hid l, lt_div_iff₀ hpQ, one_mul]
    have h1_le : (k : ℚ) + 1 ≤ l := by exact_mod_cast hl
    have hq0 : (0 : ℚ) ≤ q := by positivity
    have hqI : (0 : ℚ) < (q : ℚ) - I := sub_pos.mpr (by exact_mod_cast hIq)
    have hk0 : (0 : ℚ) ≤ k := by positivity
    have hq2 : (0 : ℚ) < 2 * (q : ℚ) - I :=
      sub_pos.mpr (by exact_mod_cast (by omega : I < 2 * q))
    have hstep1 : ((k : ℚ) + 1) * (2 * (q : ℚ) - I) ≤ (l : ℚ) * (2 * (q : ℚ) - I) :=
      mul_le_mul_of_nonneg_right h1_le hq2.le
    have hstep2 : (l : ℚ) * (2 * (q : ℚ) - I) ≤ (l : ℚ) * (((l : ℚ) + 1 - k) * q - I) :=
      mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (l : ℚ) + 1 - k - 2) hq0])
        (by positivity)
    have hdiff : ((k : ℚ) + 1) * (2 * (q : ℚ) - I) - ((k : ℚ) * q + I) =
        ((k : ℚ) + 2) * ((q : ℚ) - I) := by ring
    nlinarith [mul_pos (by linarith : (0 : ℚ) < (k : ℚ) + 2) hqI]

private lemma mul_lt_iff_lt_add_sub_div {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) :
    l * q < p ↔ l < (p + q - 1) / q := by
  have h1 : l + 1 ≤ (p + q - 1) / q ↔ (l + 1) * q ≤ p + q - 1 := Nat.le_div_iff_mul_le hq
  rw [add_mul, one_mul] at h1
  omega

private lemma two_mul_add_one_lt_of_mul_lt {p q l : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hlt : l * q < p) : 2 * l + 1 < p := by
  cases l with | zero => omega | succ m => nlinarith

/-- Total number of relevant singlet primary operators (including the vacuum) in
$\mathcal{M}(p, q)$. -/
theorem relevantSingletCount {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 3 ≤ q) :
    Nat.card { b : Primary p q // IsSinglet hp (by omega) b ∧ b.weight < 1 } =
      (p + q - 1) / q := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm; rw [← Finset.card_range ((p + q - 1) / q)]
  refine Finset.card_bij
    (fun l hl ↦ Primary.firstCol (by omega) (2 * l + 1) (by omega) (two_mul_add_one_lt_of_mul_lt
      hp hq ((mul_lt_iff_lt_add_sub_div (by omega) (by omega)).mpr (Finset.mem_range.mp hl))))
    (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(isSinglet_iff_exists_firstCol_odd hpq hp hq _).mpr ⟨l, _, rfl⟩,
        by rw [Primary.firstCol_def, Primary.weight_mk,
            kacWeight_firstCol_odd_lt_one_iff (by omega) (by omega)]
           exact (mul_lt_iff_lt_add_sub_div (by omega) (by omega)).mpr (Finset.mem_range.mp hl)⟩)
    (fun l₁ _ l₂ _ heq ↦ by
      rw [Primary.firstCol_def, Primary.firstCol_def, Primary.mk_eq_iff] at heq
      rcases heq with h | h
      · have hs := congrArg KacIdx.s h; dsimp at hs; omega
      · have hr := congrArg KacIdx.r h; simp only [KacIdx.flip_r] at hr; omega)
    (fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases (isSinglet_iff_exists_firstCol_odd hpq hp hq b).mp hb.1 with ⟨l, hl, rfl⟩
      have hw := hb.2; rw [Primary.firstCol_def, Primary.weight_mk,
        kacWeight_firstCol_odd_lt_one_iff (by omega) (by omega)] at hw
      exact ⟨l, Finset.mem_range.mpr
        ((mul_lt_iff_lt_add_sub_div (by omega) (by omega)).mp hw), rfl⟩)

/-- Number of relevant singlet primaries (including the vacuum) in the UV theory
$\mathcal{M}(kq + I, q)$. -/
theorem relevantSingletCount_uv {k q I : ℕ} (hk : 1 ≤ k) (hI1 : 1 ≤ I) (hIq : I < q)
    (hq : 3 ≤ q) (hcop : Nat.Coprime I q) :
    Nat.card { b : Primary (k * q + I) q //
        IsSinglet (p := k * q + I) (by nlinarith) (by omega) b ∧ b.weight < 1 } = k + 1 := by
  have hk3 : 3 ≤ k * q := by nlinarith
  rw [relevantSingletCount (coprime_mul_add hcop) (by omega) hq,
    show k * q + I + q - 1 = q * (k + 1) + (I - 1) by ring_nf; omega,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- Number of relevant singlet primaries (including the vacuum) in the IR theory
$\mathcal{M}(kq - I, q)$. -/
theorem relevantSingletCount_ir {k q I : ℕ} (_hk : 1 ≤ k) (hI1 : 1 ≤ I) (hIq : I < q)
    (hq : 3 ≤ q) (hcop : Nat.Coprime I q) (hsub : 2 ≤ k * q - I) :
    Nat.card { b : Primary (k * q - I) q //
        IsSinglet (p := k * q - I) (by omega) (by omega) b ∧ b.weight < 1 } = k := by
  have h1Z : ((k * q - I + q - 1 : ℕ) : ℤ) = ((q * k + (q - I - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k * q - I + q), Nat.cast_add,
      Nat.cast_sub (by omega : I ≤ k * q), Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ q - I), Nat.cast_sub (by omega : I ≤ q)]; push_cast; ring
  rw [relevantSingletCount (coprime_mul_sub (by omega) hcop) hsub hq, Int.ofNat.inj h1Z,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

/-- Number of nontrivial (non-vacuum) relevant singlet primaries in $\mathcal{M}(p, q)$. -/
theorem nontrivialRelevantSingletCount {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 3 ≤ q) :
    Nat.card { b : Primary p q //
        IsSinglet hp (by omega) b ∧ b.weight < 1 ∧ b ≠ Primary.vac hp (by omega) } =
      (p + q - 1) / q - 1 := by
  classical
  have hrec := relevantSingletCount hpq hp hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hrec ⊢
  let S := Finset.univ.filter (fun b : Primary p q ↦ IsSinglet hp (by omega) b ∧ b.weight < 1)
  have hvac_mem : Primary.vac hp (by omega) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(isSinglet_iff_exists_firstCol_odd hpq hp hq _).mpr
      ⟨0, by omega, by rw [Primary.vac_eq_mk, Primary.firstCol_def]; rfl⟩,
      by rw [Primary.weight_vac]; norm_num⟩
  have heq : Finset.univ.filter (fun b : Primary p q ↦
        IsSinglet hp (by omega) b ∧ b.weight < 1 ∧ b ≠ Primary.vac hp (by omega)) =
      S.erase (Primary.vac hp (by omega)) := by
    ext b; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [heq, Finset.card_erase_of_mem hvac_mem, hrec]

/-- $\mathcal{M}(7, 4)$ and $\mathcal{M}(5, 4)$ have the same number (`1`) of nontrivial relevant
singlets, yet distinct quantum dimensions $d_{(2, 1)}$ forbidding a duality-preserving flow. -/
theorem nontrivialRelevantSingletCount_M7_4_eq_M5_4 :
    Nat.card { b : Primary 7 4 //
        IsSinglet (by omega) (by omega) b ∧ b.weight < 1 ∧
        b ≠ Primary.vac (by omega) (by omega) } =
      Nat.card { b : Primary 5 4 //
        IsSinglet (by omega) (by omega) b ∧ b.weight < 1 ∧
        b ≠ Primary.vac (by omega) (by omega) } ∧
    Nat.card { b : Primary 7 4 //
        IsSinglet (by omega) (by omega) b ∧ b.weight < 1 ∧
        b ≠ Primary.vac (by omega) (by omega) } = 1 ∧
    qdim (p := 7) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega)) ≠
      qdim (p := 5) (q := 4) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega)) := by
  have hc7 := nontrivialRelevantSingletCount (p := 7) (q := 4) (by decide) (by omega) (by omega)
  have hc5 := nontrivialRelevantSingletCount (p := 5) (q := 4) (by decide) (by omega) (by omega)
  refine ⟨by rw [hc7, hc5], by rw [hc7], ?_⟩
  rw [ne_eq, qdim_two_one_eq_iff (by omega) (by omega) (by omega) (by decide) (by decide)]; decide

/-! ### Multi-Step Integer-$k$ RG Flows and Completeness -/

/-- Single integer-$k$ RG flow step $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$
with $k \ge 1$, $1 \le I < q$, $\gcd(I, q) = 1$, and $kq - I \ge 2$ (`§3.1`). -/
def RGFlowStep (q pUV pIR : ℕ) : Prop :=
  2 ≤ pIR ∧ ∃ k I : ℕ, 1 ≤ k ∧ 1 ≤ I ∧ I < q ∧ Nat.Coprime I q ∧
    pUV = k * q + I ∧ pIR = k * q - I

/-- Definitional unfolding lemma for `RGFlowStep`. -/
theorem RGFlowStep_def (q pUV pIR : ℕ) :
    RGFlowStep q pUV pIR ↔
      2 ≤ pIR ∧ ∃ k I : ℕ, 1 ≤ k ∧ 1 ≤ I ∧ I < q ∧ Nat.Coprime I q ∧
        pUV = k * q + I ∧ pIR = k * q - I := by
  unfold RGFlowStep; rfl

/-- IR parameter bound `2 ≤ pIR` extracted from an `RGFlowStep`. -/
theorem rgFlowStep_two_le_pIR {q pUV pIR : ℕ} (h : RGFlowStep q pUV pIR) : 2 ≤ pIR := h.1

/-- Strict parameter decrease `pIR < pUV` across a single `RGFlowStep`. -/
theorem rgFlowStep_lt {q pUV pIR : ℕ} (h : RGFlowStep q pUV pIR) : pIR < pUV := by
  rcases h with ⟨_, k, I, _, hI1, hIq, _, rfl, rfl⟩; omega

/-- UV parameter bound `2 ≤ pUV` extracted from an `RGFlowStep`. -/
theorem rgFlowStep_two_le_pUV {q pUV pIR : ℕ} (h : RGFlowStep q pUV pIR) : 2 ≤ pUV :=
  le_trans h.1 (rgFlowStep_lt h).le

/-- Every single integer-$k$ RG flow step $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$
(`q ≥ 3`) decreases `p` and `effCentralCharge`, preserves coprimality with `q`, matches all
quantum dimensions $d_{(r, 1)}$ (`1 ≤ r < q`), preserves `spinContent` of $\mathcal{H}_{L_{(2, 1)}}$
(`IR ⊆ UV`), and admits a relevant deforming singlet $\phi_{(1, 2l+1)}$ commuting with all
$L_{(r, 1)}$. -/
theorem rgFlowStep_preserves_invariants {q pUV pIR : ℕ} (hq : 3 ≤ q)
    (hstep : RGFlowStep q pUV pIR) :
    pIR < pUV ∧ Nat.Coprime pUV q ∧ Nat.Coprime pIR q ∧
      effCentralCharge pIR q < effCentralCharge pUV q ∧
      (∀ r (hr1 : 1 ≤ r) (hrq : r < q),
        qdim (p := pUV) (q := q) (rgFlowStep_two_le_pUV hstep) (by omega)
          (Primary.firstRow (rgFlowStep_two_le_pUV hstep) r hr1 hrq) =
        qdim (p := pIR) (q := q) (rgFlowStep_two_le_pIR hstep) (by omega)
          (Primary.firstRow (rgFlowStep_two_le_pIR hstep) r hr1 hrq)) ∧
      spinContent (Primary.firstRow (p := pIR) (q := q) (rgFlowStep_two_le_pIR hstep)
          2 (by omega) hq) ⊆
        spinContent (Primary.firstRow (p := pUV) (q := q) (rgFlowStep_two_le_pUV hstep)
          2 (by omega) hq) ∧
      ∃ (l : ℕ) (hl : 2 * l + 1 < pUV),
        0 < kacWeight pUV q 1 (2 * l + 1) ∧ kacWeight pUV q 1 (2 * l + 1) < 1 ∧
        IsSinglet (p := pUV) (q := q) (rgFlowStep_two_le_pUV hstep) (by omega)
          (Primary.firstCol (p := pUV) (q := q) (by omega) (2 * l + 1) (by omega) hl) := by
  rcases hstep with ⟨hpIR, k, I, hk, hI1, hIq, hcop, rfl, rfl⟩
  have hk_sing := kacWeight_firstCol_odd_leastRelevant hk hI1 hIq
  have hlt : 2 * k + 1 < k * q + I := by nlinarith
  have hIq_le : I ≤ k * q := by nlinarith
  refine ⟨by omega, coprime_mul_add hcop, coprime_mul_sub hIq_le hcop,
    effCentralCharge_uv_gt_ir hk hI1 (by omega) (by omega),
    fun r hr1 hrq ↦ qdim_firstRow_rg_invariant hk hI1 hIq hcop hpIR hr1 hrq,
    spinContent_firstRow_two_rg_subset hk hI1 hq hpIR,
    k, hlt, hk_sing.1.1, hk_sing.1.2,
    (isSinglet_iff_exists_firstCol_odd (coprime_mul_add hcop) (by omega) hq _).mpr ⟨k, hlt, rfl⟩⟩

/-- Any finite sequence `Relation.ReflTransGen (RGFlowStep q) p₁ p₂` (`q ≥ 3`, `2 ≤ p₁`,
`Nat.Coprime p₁ q`) preserves coprimality with `q` and all first-row quantum dimensions
$d_{(r, 1)}$, keeps `IR ⊆ UV` for `spinContent` of $\mathcal{H}_{L_{(2, 1)}}$, and decreases `p`
and `effCentralCharge`. -/
theorem rgFlowChain_preserves_qdim {q p₁ p₂ : ℕ} (hq : 3 ≤ q) (hp1 : 2 ≤ p₁)
    (hc1 : Nat.Coprime p₁ q) (hchain : Relation.ReflTransGen (RGFlowStep q) p₁ p₂) :
    p₂ ≤ p₁ ∧ 2 ≤ p₂ ∧ Nat.Coprime p₂ q ∧ effCentralCharge p₂ q ≤ effCentralCharge p₁ q ∧
      ∀ hp2 : 2 ≤ p₂,
        (∀ r (hr1 : 1 ≤ r) (hrq : r < q),
          qdim (p := p₁) (q := q) hp1 (by omega) (Primary.firstRow hp1 r hr1 hrq) =
            qdim (p := p₂) (q := q) hp2 (by omega) (Primary.firstRow hp2 r hr1 hrq)) ∧
        spinContent (Primary.firstRow (p := p₂) (q := q) hp2 2 (by omega) hq) ⊆
          spinContent (Primary.firstRow (p := p₁) (q := q) hp1 2 (by omega) hq) := by
  induction hchain with
  | refl => exact ⟨le_rfl, hp1, hc1, le_rfl, fun _ ↦ ⟨fun _ _ _ ↦ rfl, Set.Subset.rfl⟩⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hb1, _, _, hceff, hinv⟩
    have hst := rgFlowStep_preserves_invariants hq hbc
    have hbc_lt := hst.1
    have hb2 := rgFlowStep_two_le_pUV hbc
    have hc2 := rgFlowStep_two_le_pIR hbc
    refine ⟨le_trans hbc_lt.le hb1, hc2, hst.2.2.1, le_trans hst.2.2.2.1.le hceff, fun hp2 ↦ ?_⟩
    exact ⟨fun r hr1 hrq ↦ (hinv hb2).1 r hr1 hrq |>.trans (hst.2.2.2.2.1 r hr1 hrq),
      Set.Subset.trans hst.2.2.2.2.2.1 (hinv hb2).2⟩

private lemma rgFlowStep_predecessor {q p₁ p₂ : ℕ} (hq : 3 ≤ q) (hp1 : 2 ≤ p₁) (hp2 : 2 ≤ p₂)
    (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) (hlt : p₂ < p₁)
    (hm : p₁ % (2 * q) = p₂ % (2 * q) ∨ p₁ % (2 * q) + p₂ % (2 * q) = 2 * q) :
    ∃ p' : ℕ, RGFlowStep q p₁ p' ∧ p₂ ≤ p' ∧ p' < p₁ ∧ Nat.Coprime p' q ∧
      (p' % (2 * q) = p₂ % (2 * q) ∨ p' % (2 * q) + p₂ % (2 * q) = 2 * q) := by
  set k := p₁ / q
  set I := p₁ % q
  set p' := k * q - I
  have hdiv1 : k * q + I = p₁ := by rw [mul_comm]; exact Nat.div_add_mod p₁ q
  have hIq : I < q := Nat.mod_lt p₁ (by omega)
  have hI1 : 1 ≤ I := by
    by_contra h0; have h0' : p₁ % q = 0 := by omega
    have := Nat.le_of_dvd zero_lt_one
      (hc1 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0') dvd_rfl)
    omega
  have hcopI : Nat.Coprime I q :=
    (Nat.coprime_add_mul_right_left I q k).mp (by rwa [add_comm, hdiv1])
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hk0)
    have hp1q : p₁ < q := by rw [hk0', zero_mul, zero_add] at hdiv1; omega
    have hp2q : p₂ < q := lt_trans hlt hp1q
    rw [Nat.mod_eq_of_lt (by omega : p₁ < 2 * q), Nat.mod_eq_of_lt (by omega : p₂ < 2 * q)] at hm
    omega
  have hIq_le : I ≤ k * q := by nlinarith
  have hp'_cop : Nat.Coprime p' q := coprime_mul_sub hIq_le hcopI
  have hm' : p' % (2 * q) = p₂ % (2 * q) ∨ p' % (2 * q) + p₂ % (2 * q) = 2 * q := by
    have : NeZero (2 * q) := ⟨by omega⟩
    rw [← zmod_eq_or_eq_neg_iff hq hp'_cop hc2]
    have hZ : (p' : ZMod (2 * q)) = -(p₁ : ZMod (2 * q)) := by
      rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact ⟨k, by rw [show p' + p₁ = 2 * (k * q) by omega]; ring⟩
    rw [← zmod_eq_or_eq_neg_iff hq hc1 hc2] at hm
    rcases hm with h | h
    · exact Or.inr (by rw [hZ, h])
    · exact Or.inl (by rw [hZ, h, neg_neg])
  have hp2_le : p₂ ≤ p' := by
    set m₂ := p₂ / (2 * q); set q₂ := p₂ % (2 * q)
    have hD2 : 2 * q * m₂ + q₂ = p₂ := Nat.div_add_mod p₂ (2 * q)
    have hqm2 : q₂ < 2 * q := Nat.mod_lt p₂ (by omega)
    rcases Nat.even_or_odd k with ⟨m, hm_k⟩ | ⟨m, hm_k⟩
    · have hk2 : k = 2 * m := by omega
      have hp1m : p₁ = 2 * q * m + I := by rw [← hdiv1, hk2]; ring
      have hp'm : p' + I = 2 * q * m := by
        have hkI : k * q = 2 * q * m := by rw [hk2]; ring
        omega
      have hqm_eq : p₁ % (2 * q) = I := by
        rw [hp1m, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : I < 2 * q)]
      rw [hqm_eq] at hm
      have hm2_lt : m₂ < m := by
        by_contra hle
        have hmul : 2 * q * m ≤ 2 * q * m₂ := Nat.mul_le_mul_left (2 * q) (by omega)
        rcases hm with h | h <;> omega
      have hmul : 2 * q * (m₂ + 1) ≤ 2 * q * m := Nat.mul_le_mul_left (2 * q) (by omega)
      rw [mul_add_one] at hmul
      rcases hm with h | h <;> omega
    · have hk2 : k = 2 * m + 1 := by omega
      have hp1m : p₁ = 2 * q * m + (q + I) := by rw [← hdiv1, hk2]; ring
      have hp'm : p' + I = 2 * q * m + q := by
        have hkI : k * q = 2 * q * m + q := by rw [hk2]; ring
        omega
      have hqm_eq : p₁ % (2 * q) = q + I := by
        rw [hp1m, add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : q + I < 2 * q)]
      rw [hqm_eq] at hm
      rcases hm with h | h
      · have hm2_lt : m₂ < m := by
          by_contra hle
          have hmul : 2 * q * m ≤ 2 * q * m₂ := Nat.mul_le_mul_left (2 * q) (by omega)
          omega
        have hmul : 2 * q * (m₂ + 1) ≤ 2 * q * m := Nat.mul_le_mul_left (2 * q) (by omega)
        rw [mul_add_one] at hmul; omega
      · have hm2_le : m₂ ≤ m := by
          by_contra hlt2
          have hmul : 2 * q * (m + 1) ≤ 2 * q * m₂ := Nat.mul_le_mul_left (2 * q) (by omega)
          rw [mul_add_one] at hmul; omega
        have hmul : 2 * q * m₂ ≤ 2 * q * m := Nat.mul_le_mul_left (2 * q) hm2_le
        omega
  exact ⟨p', ⟨by omega, k, I, hk1, hI1, hIq, hcopI, hdiv1.symm, rfl⟩,
    hp2_le, by omega, hp'_cop, hm'⟩

/-- Completeness of integer-$k$ RG flows (`minimalmodelRGflow.tex:281`): for `q ≥ 3`,
`2 ≤ p₁, p₂`, and `Nat.Coprime p₁ q`, `Nat.Coprime p₂ q`, a target model $\mathcal{M}(p_2, q)$
is reachable from $\mathcal{M}(p_1, q)$ by a finite sequence of `RGFlowStep` steps
$\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$ if and only if $p_2 \le p_1$ and the preserved
$SU(2)_{q-2}$ quantum dimensions match (equivalently $d_{(2, 1)}$ matches). -/
theorem rgFlowChain_complete {q p₁ p₂ : ℕ} (hq : 3 ≤ q) (hp1 : 2 ≤ p₁) (hp2 : 2 ≤ p₂)
    (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) :
    (p₂ ≤ p₁ ∧
      qdim (p := p₁) (q := q) hp1 (by omega) (Primary.firstRow hp1 2 (by omega) hq) =
        qdim (p := p₂) (q := q) hp2 (by omega) (Primary.firstRow hp2 2 (by omega) hq)) ↔
      Relation.ReflTransGen (RGFlowStep q) p₁ p₂ := by
  constructor
  · rintro ⟨hle, hqd⟩
    rw [qdim_two_one_eq_iff hq hp1 hp2 hc1 hc2] at hqd
    have aux : ∀ n p : ℕ, p ≤ n → 2 ≤ p → Nat.Coprime p q → p₂ ≤ p →
        (p % (2 * q) = p₂ % (2 * q) ∨ p % (2 * q) + p₂ % (2 * q) = 2 * q) →
        Relation.ReflTransGen (RGFlowStep q) p p₂ := by
      intro n
      induction n with
      | zero => intro p h0 _ _ hp2_le _; omega
      | succ n ih =>
        intro p hle_n hp hc hp2_le hm
        rcases Nat.eq_or_lt_of_le hp2_le with rfl | hlt
        · exact Relation.ReflTransGen.refl
        · obtain ⟨p', hstep, hp2_p', hp'_lt, hcp', hm'⟩ :=
            rgFlowStep_predecessor hq hp hp2 hc hc2 hlt hm
          exact Relation.ReflTransGen.head hstep
            (ih p' (by omega) (by omega) hcp' hp2_p' hm')
    exact aux p₁ p₁ le_rfl hp1 hc1 hle hqd
  · intro hchain
    have hinv := rgFlowChain_preserves_qdim hq hp1 hc1 hchain
    exact ⟨hinv.1, (hinv.2.2.2.2 hp2).1 2 (by omega) hq⟩

/-- For fixed $k \ge 1$ and $q \ge 1$, the conformal weight $h_{1, 2k+1}$ in
$\mathcal{M}(kq + I, q)$ is strictly decreasing in $I$ (`§5`, `minimalmodelRGflow.tex:639`). -/
theorem kacWeight_deform_strictAnti_I {k q I₁ I₂ : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hlt : I₁ < I₂) :
    kacWeight (k * q + I₂) q 1 (2 * k + 1) < kacWeight (k * q + I₁) q 1 (2 * k + 1) := by
  have hid (I : ℕ) (hpos : 0 < k * q + I) :
      kacWeight (k * q + I) q 1 (2 * k + 1) = ((k : ℚ) * q * (k + 1)) / ((k : ℚ) * q + I) - k := by
    rw [kacWeight_one_sub_one_sq (k * q + I) q (2 * k + 1) hpos hq]
    have hne : ((k : ℚ) * q + I) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast; field_simp [hne]; ring
  have hp1 : 0 < k * q + I₁ := by nlinarith
  have hp2 : 0 < k * q + I₂ := by nlinarith
  rw [hid I₁ hp1, hid I₂ hp2]
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hden1 : (0 : ℚ) < (k : ℚ) * q + I₁ := by exact_mod_cast hp1
  have hden2 : (k : ℚ) * q + I₁ < (k : ℚ) * q + I₂ := by
    exact_mod_cast (by omega : k * q + I₁ < k * q + I₂)
  linarith [div_lt_div_of_pos_left (by positivity : (0 : ℚ) < (k : ℚ) * q * (k + 1)) hden1 hden2]

/-- In $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$, the effective central charge drop
$c_{\mathrm{eff}}(kq + I, q) - c_{\mathrm{eff}}(kq - I, q)$ increases strictly with $I$
(`§5`, `minimalmodelRGflow.tex:639`). -/
theorem effCentralCharge_diff_strictMono_I {k q I₁ I₂ : ℕ} (_hk : 1 ≤ k) (hq : 1 ≤ q)
    (hlt : I₁ < I₂) (hI2 : I₂ < k * q) :
    effCentralCharge (k * q + I₁) q - effCentralCharge (k * q - I₁) q <
      effCentralCharge (k * q + I₂) q - effCentralCharge (k * q - I₂) q := by
  have ha1 := effCentralCharge_strictMono_left (by omega) hq (by omega : k * q + I₁ < k * q + I₂)
  have ha2 := effCentralCharge_strictMono_left (by omega : 0 < k * q - I₂) hq
    (by omega : k * q - I₂ < k * q - I₁)
  linarith

end Papers.arxiv_2407_21353
