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
public import PaperLib.CategoryTheory.ModularTensorExtension.FusionSubcategory
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Examples at $q = 5$ and $q = 2$: Fibonacci Flows and Degenerate $\mathbb{Z}_2$ Limits

Formalizes Sections 4.3 and 4.4 of Tanaka--Nakayama (`arXiv:2407.21353v1`,
`minimalmodelRGflow.tex:563-633`, Tables 5--6): `totient_five`, Table 5 quantum dimensions
(`qdim_firstRow_{two,three,four}_M_p_5`, `tableMp5_values`), Table 6 / Eq. (31)--(33) spin
contents (`spinContent_vac`, `spinContent_M_p_5_L{21_formula,21,31,41}`,
`spinContent_M_2_5_L{21,41}`, `table4_values`, `M_p_5_qdim_eq_iff_spinContent_eq`), Fibonacci
fusion subring & $k = 3/2$ flows (`fibSubringMap`, `M_p_5_fibonacci_fusion`,
`M_2_5_leeYang_fibonacci_fusion`, `M_2_5_identifications`, `M_8_5_to_M_2_5_example`,
`M_8_5_to_M_7_5_halfInt_example`, `M_9_5_to_M_6_5_halfInt_example`), and $q = 2$ / $kq - I = 2$
limits (`q_eq_two_no_z2`, `M_2k_add_1_2_deform_outside_kac`, `primary2kAdd1Two{Seq,Odd}Equiv`,
`M_2k_add_1_2_primary_reps`, `flow_to_M_2_q_z2_fate`, `flow_to_M_2_q_classification`,
`M_4_3_to_M_2_3_example`).
-/

public section

namespace Papers.arxiv_2407_21353

/-! ### Section 4.3: $\mathcal{M}(5k+I, 5) \to \mathcal{M}(5k-I, 5)$ and Table 5 -/

/-- Euler's totient $\varphi(5) = 4$ gives the four integer-$k$ flow families at $q = 5$. -/
theorem totient_five : Nat.totient 5 = 4 := by decide

private lemma two_mul_cos_pi_div_five : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

private lemma two_mul_cos_two_pi_div_five :
    2 * Real.cos (2 * Real.pi / 5) = Real.goldenRatio⁻¹ := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    show Real.cos (Real.pi / 5) = Real.goldenRatio / 2 by linarith [two_mul_cos_pi_div_five],
    Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  linarith [Real.goldenRatio_sq]

private lemma qdim_firstRow_three_eq_sq_sub_one {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 4 ≤ q) :
    qdim (p := p) (q := q) hp (by omega) (Primary.firstRow hp 3 (by omega) hq) =
      qdim (p := p) (q := q) hp (by omega)
        (Primary.firstRow hp 2 (by omega) (by omega)) ^ 2 - 1 := by
  rw [qdim_firstRow hpq hp (by omega) 3 (by omega) hq, qdim_two_one hpq hp (by omega)]
  set θ := Real.pi * (p : ℝ) / q
  have hsin : Real.sin θ ≠ 0 := by
    simpa [θ] using sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q)
  have h3 : Real.sin (θ * (3 : ℕ)) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
    rw [show θ * (3 : ℕ) = 2 * θ + θ by push_cast; ring, Real.sin_add, Real.sin_two_mul,
      Real.cos_two_mul]; ring
  rw [h3, show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul, mul_div_cancel_left₀ _ hsin]; ring

private lemma mod_ten_mem_coprime_five {p : ℕ} (hp5 : Nat.Coprime p 5) :
    p % 10 = 1 ∨ p % 10 = 2 ∨ p % 10 = 3 ∨ p % 10 = 4 ∨
      p % 10 = 6 ∨ p % 10 = 7 ∨ p % 10 = 8 ∨ p % 10 = 9 := by
  have h5 : p % 5 ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd zero_lt_one (hp5 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
    omega
  omega

/-- Quantum dimension $d_{(2, 1)}$ in $\mathcal{M}(p, 5)$ via `Real.goldenRatio` (Table 5). -/
theorem qdim_firstRow_two_M_p_5 {p : ℕ} (hp : 2 ≤ p) (hp5 : Nat.Coprime p 5) :
    qdim (p := p) (q := 5) hp (by omega) (Primary.firstRow hp 2 (by omega) (by omega)) =
      if p % 10 = 1 ∨ p % 10 = 9 then -Real.goldenRatio
      else if p % 10 = 4 ∨ p % 10 = 6 then Real.goldenRatio
      else if p % 10 = 3 ∨ p % 10 = 7 then Real.goldenRatio⁻¹
      else -Real.goldenRatio⁻¹ := by
  rw [qdim_two_one hp5 hp (by omega)]
  have hdiv : Real.pi * (p : ℝ) / ((5 : ℕ) : ℝ) =
      Real.pi * ((p % 10 : ℕ) : ℝ) / 5 + (((p / 10 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hp10 : (p : ℝ) = 10 * ((p / 10 : ℕ) : ℝ) + ((p % 10 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod p 10).symm
    rw [hp10, Int.cast_natCast]; norm_num; ring
  rw [hdiv, Real.cos_add_int_mul_two_pi]
  rcases mod_ten_mem_coprime_five hp5 with h | h | h | h | h | h | h | h <;>
    (rw [h]; push_cast; split_ifs <;> try (exfalso; tauto))
  · rw [mul_one]; linarith [two_mul_cos_pi_div_five]
  · rw [show Real.pi * 2 / 5 = 2 * Real.pi / 5 by ring]; linarith [two_mul_cos_two_pi_div_five]
  · rw [show Real.pi * 3 / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub]
    linarith [two_mul_cos_two_pi_div_five]
  · rw [show Real.pi * 4 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
    linarith [two_mul_cos_pi_div_five]
  · rw [show Real.pi * 6 / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi]
    linarith [two_mul_cos_pi_div_five]
  · rw [show Real.pi * 7 / 5 = 2 * Real.pi / 5 + Real.pi by ring, Real.cos_add_pi]
    linarith [two_mul_cos_two_pi_div_five]
  · rw [show Real.pi * 8 / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]; linarith [two_mul_cos_two_pi_div_five]
  · rw [show Real.pi * 9 / 5 = -(Real.pi / 5) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]; linarith [two_mul_cos_pi_div_five]

/-- Quantum dimension $d_{(3, 1)}$ in $\mathcal{M}(p, 5)$ via `Real.goldenRatio` (Table 5). -/
theorem qdim_firstRow_three_M_p_5 {p : ℕ} (hp : 2 ≤ p) (hp5 : Nat.Coprime p 5) :
    qdim (p := p) (q := 5) hp (by omega) (Primary.firstRow hp 3 (by omega) (by omega)) =
      if p % 5 = 1 ∨ p % 5 = 4 then Real.goldenRatio else -Real.goldenRatio⁻¹ := by
  rw [qdim_firstRow_three_eq_sq_sub_one hp5 hp (by omega), qdim_firstRow_two_M_p_5 hp hp5]
  have h5 : p % 5 = (p % 10) % 5 := by omega
  rcases mod_ten_mem_coprime_five hp5 with h | h | h | h | h | h | h | h <;>
    (rw [h5, h]; split_ifs <;> try (exfalso; tauto)
     try rw [neg_sq]
     first | linarith [Real.goldenRatio_sq] |
       (rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; linarith [Real.goldenRatio_sq]))

/-- Quantum dimension $d_{(4, 1)}$ of the $\mathbb{Z}_2$ line in $\mathcal{M}(p, 5)$ (Table 5). -/
theorem qdim_firstRow_four_M_p_5 {p : ℕ} (hp : 2 ≤ p) (hp5 : Nat.Coprime p 5) :
    qdim (p := p) (q := 5) hp (by omega) (Primary.firstRow hp 4 (by omega) (by omega)) =
      if Even p then 1 else -1 := by
  rw [← Primary.z2Line_def hp (by omega)]
  rcases Nat.even_or_odd p with hp_ev | hp_odd
  · simp [hp_ev, qdim_z2Line_eq_one hp5 hp (by omega) (Or.inl hp_ev)]
  · simp [Nat.not_even_iff_odd.mpr hp_odd,
      qdim_z2Line_eq_neg_one hp5 hp (by omega) hp_odd (by decide)]

/-- Table 5: exact quantum dimensions $(d_{(2,1)}, d_{(3,1)}, d_{(4,1)})$
for all eight tabulated values $p \in \{2, 3, 4, 6, 7, 8, 9, 11\}$. -/
theorem tableMp5_values :
    let qd (p : ℕ) (hp : 2 ≤ p) :=
      (qdim hp (by omega) (Primary.firstRow (q := 5) hp 2 (by omega) (by omega)),
       qdim hp (by omega) (Primary.firstRow (q := 5) hp 3 (by omega) (by omega)),
       qdim hp (by omega) (Primary.firstRow (q := 5) hp 4 (by omega) (by omega)))
    qd 2 (by omega) = (-Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹, 1) ∧
    qd 3 (by omega) = (Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹, -1) ∧
    qd 4 (by omega) = (Real.goldenRatio, Real.goldenRatio, 1) ∧
    qd 6 (by omega) = (Real.goldenRatio, Real.goldenRatio, 1) ∧
    qd 7 (by omega) = (Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹, -1) ∧
    qd 8 (by omega) = (-Real.goldenRatio⁻¹, -Real.goldenRatio⁻¹, 1) ∧
    qd 9 (by omega) = (-Real.goldenRatio, Real.goldenRatio, -1) ∧
    qd 11 (by omega) = (-Real.goldenRatio, Real.goldenRatio, -1) := by
  intro qd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [qd]; rw [qdim_firstRow_two_M_p_5 (by omega) (by decide),
      qdim_firstRow_three_M_p_5 (by omega) (by decide),
      qdim_firstRow_four_M_p_5 (by omega) (by decide)]; norm_num [Nat.even_iff])

/-! ### Section 4.3: Spin Contents (Eq. (31)--(33)) and Table 6 -/

private lemma addCircle_one_eq_of_sub_int {x y : ℚ} (n : ℤ) (h : x - y = n) :
    (↑x : AddCircle (1 : ℚ)) = ↑y := (addCircle_one_coe_eq_iff x y).mpr ⟨n, h⟩

/-- Spin content of the vacuum defect line $L_{(1, 1)}$ in $\mathcal{M}(p, q)$ is $\{0\}$. -/
theorem spinContent_vac {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    spinContent (Primary.vac hp hq) = {(0 : AddCircle (1 : ℚ))} := by
  ext s; rw [mem_spinContent_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Primary.vac hp hq, Primary.vac hp hq,
    by simp [fusionCoeff_vac_left hpq hp hq], by simp⟩⟩
  rintro ⟨c, d, hne, rfl⟩
  rw [← fusionCoeff_symm_out, fusionCoeff_vac_right hpq hp hq] at hne
  have hcd : c = d := by by_contra h; simp [h] at hne
  subst hcd; simp

private lemma fusionCoeff_firstRow_extract_five {p : ℕ} (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r)
    (hr5 : r < 5) (x y : KacIdx p 5)
    (hne : fusionCoeff (Primary.mk x) (Primary.mk y) (Primary.firstRow hp r hr1 hr5) ≠ 0) :
    ∃ y' : KacIdx p 5, Primary.mk y = Primary.mk y' ∧ x.s = y'.s ∧ su2Channel 5 x.r y'.r r = 1 := by
  rw [fusionCoeff_mk_firstRow hp (by omega)] at hne
  have := su2Channel_le_one 5 x.r y.r r; have := su2Channel_le_one 5 x.r y.r (5 - r)
  rcases (show (x.s = y.s ∧ su2Channel 5 x.r y.r r = 1) ∨
      (x.s + y.s = p ∧ su2Channel 5 x.r y.r (5 - r) = 1) by split_ifs at hne <;> omega) with
    ⟨hs, hsu2⟩ | ⟨hsum, hsu2⟩
  · exact ⟨y, rfl, hs, hsu2⟩
  · refine ⟨y.flip, (Primary.mk_flip y).symm, by rw [KacIdx.flip_s]; omega, ?_⟩
    rw [KacIdx.flip_r, su2Channel_comm, show r = 5 - (5 - r) by omega,
      su2Channel_flip_left_right y.r x.r (5 - r) y.hr_pos y.hr_lt x.hr_pos x.hr_lt
        (by omega) (by omega), su2Channel_comm]
    exact hsu2

/-- Eq. (31) (`minimalmodelRGflow.tex:583`): exact parametrization of
$\mathrm{spinContent}(L_{(2, 1)})$ in $\mathcal{M}(p, 5)$ for all $p \ge 2$. -/
theorem spinContent_M_p_5_L21_formula {p : ℕ} (hp : 2 ≤ p) :
    spinContent (Primary.firstRow (p := p) (q := 5) hp 2 (by omega) (by omega)) =
      { u : AddCircle (1 : ℚ) | ∃ m : ℕ, 1 ≤ m ∧ m ≤ p - 1 ∧
        (u = ↑(3 * (p : ℚ) / 20 - (m : ℚ) / 2) ∨ u = ↑(-(3 * (p : ℚ) / 20 - (m : ℚ) / 2)) ∨
         u = ↑(((p : ℚ) - 2 * (m : ℚ)) / 4) ∨ u = ↑(-(((p : ℚ) - 2 * (m : ℚ)) / 4)) ∨
         u = ↑(7 * (p : ℚ) / 20 - (m : ℚ) / 2) ∨ u = ↑(-(7 * (p : ℚ) / 20 - (m : ℚ) / 2))) } := by
  ext u; simp only [Set.mem_ofPred_eq]; constructor
  · rw [mem_spinContent_iff]; rintro ⟨c, d, hne, rfl⟩
    induction c using Primary.ind with | h x => induction d using Primary.ind with | h y =>
    rcases fusionCoeff_firstRow_extract_five hp 2 (by omega) (by omega) x y hne with
      ⟨y', hy, hs, hsu2⟩
    rw [hy, Primary.weight_mk, Primary.weight_mk]; rw [su2Channel_eq_one_iff] at hsu2
    have := x.hr_pos; have := x.hr_lt; have := y'.hr_pos; have := y'.hr_lt
    have := x.hs_pos; have := x.hs_lt
    refine ⟨x.s, ‹_›, by omega, ?_⟩
    have step (t : ℕ) := kacWeight_step_r p 5 t x.s (by omega) (by omega)
    rcases (show (x.r = 2 ∧ y'.r = 1) ∨ (x.r = 1 ∧ y'.r = 2) ∨ (x.r = 3 ∧ y'.r = 2) ∨
        (x.r = 2 ∧ y'.r = 3) ∨ (x.r = 4 ∧ y'.r = 3) ∨ (x.r = 3 ∧ y'.r = 4) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hs]
    · exact Or.inl (by rw [step 1]; congr 1; ring)
    · exact Or.inr (Or.inl (by rw [← neg_sub (kacWeight p 5 2 x.s), step 1]; congr 1; ring))
    · exact Or.inr (Or.inr (Or.inl (by rw [step 2]; congr 1; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [← neg_sub (kacWeight p 5 3 x.s), step 2]; congr 1; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [step 3]; congr 1; ring)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by rw [← neg_sub (kacWeight p 5 4 x.s), step 3]; congr 1; ring)))))
  · rintro ⟨m, hm1, hmp, h⟩
    have wit (t : ℕ) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (d : ℚ)
        (hd : d = kacWeight p 5 (t + 1) m - kacWeight p 5 t m) :
        (↑d : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.firstRow (p := p) (q := 5) hp 2 (by omega) (by omega)) ∧
        (↑(-d) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.firstRow (p := p) (q := 5) hp 2 (by omega) (by omega)) := by
      let a : KacIdx p 5 := ⟨t + 1, m, by omega, by omega, hm1, by omega⟩
      let b : KacIdx p 5 := ⟨t, m, by omega, by omega, hm1, by omega⟩
      have hna : fusionCoeff (Primary.mk a) (Primary.mk b)
          (Primary.firstRow (p := p) (q := 5) hp 2 (by omega) (by omega)) ≠ 0 := by
        rw [fusionCoeff_mk_firstRow hp (by omega)]
        simp [(su2Channel_eq_one_iff 5 (t + 1) t 2).mpr (by omega)]
      refine ⟨?_, ?_⟩ <;> rw [mem_spinContent_iff, hd]
      · exact ⟨Primary.mk a, Primary.mk b, hna, by simp [a, b]⟩
      · exact ⟨Primary.mk b, Primary.mk a, by rwa [fusionCoeff_comm], by simp [a, b, neg_sub]⟩
    have w1 := wit 1 le_rfl (by omega) (3 * (p : ℚ) / 20 - m / 2)
      (by rw [kacWeight_step_r p 5 1 m (by omega) (by omega)]; ring)
    have w2 := wit 2 (by omega) (by omega) (((p : ℚ) - 2 * m) / 4)
      (by rw [kacWeight_step_r p 5 2 m (by omega) (by omega)]; ring)
    have w3 := wit 3 (by omega) le_rfl (7 * (p : ℚ) / 20 - m / 2)
      (by rw [kacWeight_step_r p 5 3 m (by omega) (by omega)]; ring)
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact w1.1; exact w1.2; exact w2.1; exact w2.2; exact w3.1; exact w3.2]

private def l21Coeff : Fin 3 → ℕ | 0 => 3 | 1 => 5 | 2 => 7

private def l21ZMod (r : ZMod 20) : Finset (ZMod 20) :=
  Finset.univ.image fun x : Fin 3 × Bool × Bool ↦
    let v := (l21Coeff x.1 : ZMod 20) * r + if x.2.1 then 10 else 0
    if x.2.2 then -v else v

private lemma ten_mul_zmod20_even {n : ℤ} (h : Even n) : (10 : ZMod 20) * (n : ZMod 20) = 0 := by
  rcases h with ⟨t, rfl⟩; push_cast
  rw [show (10 : ZMod 20) * (t + t) = 20 * t by ring, show (20 : ZMod 20) = 0 from rfl, zero_mul]

private lemma ten_mul_zmod20_odd {n : ℤ} (h : Odd n) : (10 : ZMod 20) * (n : ZMod 20) = 10 := by
  rcases h with ⟨t, rfl⟩; push_cast
  rw [show (10 : ZMod 20) * (2 * t + 1) = 20 * t + 10 by ring,
    show (20 : ZMod 20) = 0 from rfl, zero_mul, zero_add]

private lemma exists_m12_zmod20 (c : ℤ) (b : Bool) :
    ∃ m : ℕ, (m = 1 ∨ m = 2) ∧
      (10 : ZMod 20) * ((c - m : ℤ) : ZMod 20) = if b then 10 else 0 := by
  rcases Int.even_or_odd c with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> cases b
  · exact ⟨2, Or.inr rfl, ten_mul_zmod20_even ⟨t - 1, by ring⟩⟩
  · exact ⟨1, Or.inl rfl, ten_mul_zmod20_odd ⟨t - 1, by ring⟩⟩
  · exact ⟨1, Or.inl rfl, ten_mul_zmod20_even ⟨t, by ring⟩⟩
  · exact ⟨2, Or.inr rfl, ten_mul_zmod20_odd ⟨t - 1, by ring⟩⟩

private lemma rat_div20_coe (c p m k r : ℕ) (hp_eq : p = 10 * k + r) :
    (↑((c : ℚ) * p / 20 - (m : ℚ) / 2) : AddCircle (1 : ℚ)) =
      ZMod.toRatAddCircle 20 ((c : ZMod 20) * r +
        (10 : ZMod 20) * (((c : ℤ) * k - m : ℤ) : ZMod 20)) := by
  have hq : (c : ℚ) * p / 20 - (m : ℚ) / 2 =
      ((((c : ℤ) * r + 10 * ((c : ℤ) * k - m) : ℤ) : ℚ) / ((20 : ℕ) : ℚ)) := by
    have : (p : ℚ) = 10 * k + r := by exact_mod_cast hp_eq
    rw [this]; push_cast; ring
  rw [hq, ← ZMod.toRatAddCircle_intCast]; congr 1; push_cast; ring

private lemma spinContent_M_p_5_L21_eq_image {p : ℕ} (hp : 3 ≤ p) :
    spinContent (Primary.firstRow (p := p) (q := 5) (by omega) 2 (by omega) (by omega)) =
      (ZMod.toRatAddCircle 20) '' (l21ZMod ((p % 10 : ℕ) : ZMod 20) : Set (ZMod 20)) := by
  rw [spinContent_M_p_5_L21_formula (by omega)]
  set k := p / 10; set r := p % 10
  have hp_eq : p = 10 * k + r := (Nat.div_add_mod p 10).symm
  have hmem (i : Fin 3) (m : ℕ) (sgn : Bool) :
      let v := ZMod.toRatAddCircle 20 ((l21Coeff i : ZMod 20) * r +
        (10 : ZMod 20) * (((l21Coeff i : ℤ) * k - m : ℤ) : ZMod 20))
      (if sgn then -v else v) ∈ (ZMod.toRatAddCircle 20) '' (l21ZMod r : Set (ZMod 20)) := by
    dsimp only
    rcases Int.even_or_odd ((l21Coeff i : ℤ) * k - m) with hev | hodd
    · refine ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨i, false, sgn⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [ten_mul_zmod20_even hev]; cases sgn <;> simp
    · refine ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨i, true, sgn⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      rw [ten_mul_zmod20_odd hodd]; cases sgn <;> simp
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]; constructor
  · rintro ⟨m, _, _, h⟩
    have step (i : Fin 3) (sgn : Bool) :
        (if sgn then -(↑((l21Coeff i : ℚ) * p / 20 - m / 2) : AddCircle (1 : ℚ))
         else ↑((l21Coeff i : ℚ) * p / 20 - m / 2)) ∈
          (ZMod.toRatAddCircle 20) '' (l21ZMod r : Set (ZMod 20)) := by
      have hm := hmem i m sgn; rwa [← rat_div20_coe (l21Coeff i) p m k r hp_eq] at hm
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [simpa [l21Coeff] using step 0 false; simpa [l21Coeff] using step 0 true;
       simpa [l21Coeff, show ((p : ℚ) - 2 * m) / 4 = 5 * p / 20 - m / 2 by ring] using
         step 1 false;
       simpa [l21Coeff, show ((p : ℚ) - 2 * m) / 4 = 5 * p / 20 - m / 2 by ring] using
         step 1 true;
       simpa [l21Coeff] using step 2 false; simpa [l21Coeff] using step 2 true]
  · rintro ⟨a, ha, rfl⟩
    rw [l21ZMod, Finset.mem_image] at ha; rcases ha with ⟨⟨i, b, sgn⟩, _, rfl⟩
    obtain ⟨m, hm, heq⟩ := exists_m12_zmod20 ((l21Coeff i : ℤ) * k) b
    refine ⟨m, by omega, by omega, ?_⟩
    have hcoe : ZMod.toRatAddCircle 20 ((l21Coeff i : ZMod 20) * r + if b then 10 else 0) =
        ↑((l21Coeff i : ℚ) * p / 20 - m / 2) := by rw [← heq, ← rat_div20_coe _ p m k r hp_eq]
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fin_cases i <;>
      simp only [l21Coeff] at hcoe ⊢
    · exact Or.inl hcoe
    · exact Or.inr (Or.inr (Or.inl (by rw [hcoe]; congr 1; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcoe))))
    · exact Or.inr (Or.inl (by rw [map_neg, hcoe, ← AddCircle.coe_neg]; congr 1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [map_neg, hcoe, ← AddCircle.coe_neg]; congr 1; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by rw [map_neg, hcoe, ← AddCircle.coe_neg]; congr 1)))))

private lemma toRat20_eq (z : ZMod 20) (n : ℕ) (h : z.val = n) :
    ZMod.toRatAddCircle 20 z = (↑((n : ℚ) / 20) : AddCircle (1 : ℚ)) := by
  subst h; conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast (R := ZMod 20)]
  rw [ZMod.toRatAddCircle_intCast]; push_cast; rfl

private lemma toRat20_pairs (na nb nc : ℕ) {a b c : ZMod 20}
    (ha : a.val = na) (hb : b.val = nb) (hc : c.val = nc) :
    (ZMod.toRatAddCircle 20) '' (({a, -a, b, -b, c, -c} : Finset (ZMod 20)) : Set _) =
      {↑((na : ℚ) / 20), -↑((na : ℚ) / 20), ↑((nb : ℚ) / 20), -↑((nb : ℚ) / 20),
       ↑((nc : ℚ) / 20), -↑((nc : ℚ) / 20)} := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    map_neg, toRat20_eq _ _ ha, toRat20_eq _ _ hb, toRat20_eq _ _ hc]

private lemma toRat20_sym0 (na nb : ℕ) {a b : ZMod 20} (ha : a.val = na) (hb : b.val = nb) :
    (ZMod.toRatAddCircle 20) '' (({0, a, -a, b, -b, 10} : Finset (ZMod 20)) : Set _) =
      {0, ↑((na : ℚ) / 20), -↑((na : ℚ) / 20), ↑((nb : ℚ) / 20), -↑((nb : ℚ) / 20),
       ↑(1 / 2 : ℚ)} := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    map_zero, map_neg, toRat20_eq _ _ ha, toRat20_eq _ _ hb, toRat20_eq 10 10 rfl]; norm_num

/-- Spin content of $\mathcal{H}_{L_{(2, 1)}}$ in $\mathcal{M}(p, 5)$ for $p \ge 3$ coprime to $5$,
classified by $p \bmod 10$ (Table 6). -/
theorem spinContent_M_p_5_L21 {p : ℕ} (hp : 3 ≤ p) (hp5 : Nat.Coprime p 5) :
    spinContent (Primary.firstRow (p := p) (q := 5) (by omega) 2 (by omega) (by omega)) =
      if p % 10 = 3 ∨ p % 10 = 7 then
        {↑(1 / 20 : ℚ), ↑(-1 / 20 : ℚ), ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ),
         ↑(9 / 20 : ℚ), ↑(-9 / 20 : ℚ)}
      else if p % 10 = 4 ∨ p % 10 = 6 then
        {0, ↑(1 / 10 : ℚ), ↑(-1 / 10 : ℚ), ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ), ↑(1 / 2 : ℚ)}
      else if p % 10 = 2 ∨ p % 10 = 8 then
        {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ), ↑(3 / 10 : ℚ), ↑(-3 / 10 : ℚ), ↑(1 / 2 : ℚ)}
      else
        {↑(3 / 20 : ℚ), ↑(-3 / 20 : ℚ), ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ),
         ↑(7 / 20 : ℚ), ↑(-7 / 20 : ℚ)} := by
  rw [spinContent_M_p_5_L21_eq_image hp]
  rcases mod_ten_mem_coprime_five hp5 with h | h | h | h | h | h | h | h <;>
    (rw [h]; split_ifs <;> try (exfalso; tauto))
  · rw [show l21ZMod (1 : ℕ) = {3, -3, 5, -5, 7, -7} by decide, toRat20_pairs 3 5 7 rfl rfl rfl]
    norm_num
  · rw [show l21ZMod (2 : ℕ) = {0, 4, -4, 6, -6, 10} by decide, toRat20_sym0 4 6 rfl rfl]
    norm_num
  · rw [show l21ZMod (3 : ℕ) = {1, -1, 5, -5, 9, -9} by decide, toRat20_pairs 1 5 9 rfl rfl rfl]
    norm_num
  · rw [show l21ZMod (4 : ℕ) = {0, 2, -2, 8, -8, 10} by decide, toRat20_sym0 2 8 rfl rfl]
    norm_num
  · rw [show l21ZMod (6 : ℕ) = {0, 2, -2, 8, -8, 10} by decide, toRat20_sym0 2 8 rfl rfl]
    norm_num
  · rw [show l21ZMod (7 : ℕ) = {1, -1, 5, -5, 9, -9} by decide, toRat20_pairs 1 5 9 rfl rfl rfl]
    norm_num
  · rw [show l21ZMod (8 : ℕ) = {0, 4, -4, 6, -6, 10} by decide, toRat20_sym0 4 6 rfl rfl]
    norm_num
  · rw [show l21ZMod (9 : ℕ) = {3, -3, 5, -5, 7, -7} by decide, toRat20_pairs 3 5 7 rfl rfl rfl]
    norm_num

/-- In $\mathcal{M}(2, 5)$, $\mathcal{H}_{L_{(2, 1)}}$ has spin content $\{0, \pm \frac{1}{5}\}$
(Table 6, $p = 2$ column). -/
theorem spinContent_M_2_5_L21 :
    spinContent (Primary.firstRow (p := 2) (q := 5) le_rfl 2 (by omega) (by omega)) =
      {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} := by
  rw [spinContent_M_p_5_L21_formula le_rfl]
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨m, hm1, hm2, h⟩; obtain rfl : m = 1 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (by congr 1; norm_num))
    · exact Or.inr (Or.inl (by congr 1; norm_num))
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by congr 1; norm_num))
    · exact Or.inr (Or.inr (by congr 1; norm_num))
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, le_rfl, le_rfl, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
    · exact ⟨1, le_rfl, le_rfl, Or.inr (Or.inl (by congr 1; norm_num))⟩
    · exact ⟨1, le_rfl, le_rfl, Or.inl (by congr 1; norm_num)⟩

/-- Eq. (32) (`minimalmodelRGflow.tex:587`) and Table 6: spin content of $\mathcal{H}_{L_{(3, 1)}}$
in $\mathcal{M}(p, 5)$ for all $p \ge 2$ coprime to $5$. -/
theorem spinContent_M_p_5_L31 {p : ℕ} (hp : 2 ≤ p) (hp5 : Nat.Coprime p 5) :
    spinContent (Primary.firstRow (p := p) (q := 5) hp 3 (by omega) (by omega)) =
      if p % 5 = 2 ∨ p % 5 = 3 then {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)}
      else {0, ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ)} := by
  have hgen : spinContent (Primary.firstRow (p := p) (q := 5) hp 3 (by omega) (by omega)) =
      {0, ↑(2 * (p : ℚ) / 5), ↑(-(2 * (p : ℚ) / 5))} := by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rw [mem_spinContent_iff]; rintro ⟨c, d, hne, rfl⟩
      induction c using Primary.ind with | h x => induction d using Primary.ind with | h y =>
      rcases fusionCoeff_firstRow_extract_five hp 3 (by omega) (by omega) x y hne with
        ⟨y', hy, hs, hsu2⟩
      rw [hy, Primary.weight_mk, Primary.weight_mk]; rw [su2Channel_eq_one_iff] at hsu2
      have := x.hr_pos; have := x.hr_lt; have := y'.hr_pos; have := y'.hr_lt
      have s1 := kacWeight_step_two_r p 5 1 x.s (by omega) (by omega)
      have s2 := kacWeight_step_two_r p 5 2 x.s (by omega) (by omega)
      rw [show (1 + 2 : ℕ) = 3 from rfl] at s1; rw [show (2 + 2 : ℕ) = 4 from rfl] at s2
      push_cast at s1 s2
      rcases (show (x.r = 2 ∧ y'.r = 2) ∨ (x.r = 3 ∧ y'.r = 3) ∨ (x.r = 3 ∧ y'.r = 1) ∨
          (x.r = 1 ∧ y'.r = 3) ∨ (x.r = 4 ∧ y'.r = 2) ∨ (x.r = 2 ∧ y'.r = 4) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hs]
      · exact Or.inl (by rw [sub_self]; rfl)
      · exact Or.inl (by rw [sub_self]; rfl)
      · exact Or.inr (Or.inl (addCircle_one_eq_of_sub_int (-(x.s : ℤ)) (by push_cast; linarith)))
      · rw [← neg_sub (kacWeight p 5 3 x.s)]
        exact Or.inr (Or.inr (addCircle_one_eq_of_sub_int (x.s : ℤ) (by push_cast; linarith)))
      · exact Or.inr (Or.inr
          (addCircle_one_eq_of_sub_int ((p : ℤ) - x.s) (by push_cast; linarith)))
      · rw [← neg_sub (kacWeight p 5 4 x.s)]
        exact Or.inr (Or.inl
          (addCircle_one_eq_of_sub_int ((x.s : ℤ) - p) (by push_cast; linarith)))
    · have wit (r₁ r₂ : ℕ) (h1 : 1 ≤ r₁) (h1' : r₁ < 5) (h2 : 1 ≤ r₂) (h2' : r₂ < 5)
          (hch : su2Channel 5 r₁ r₂ 3 = 1) :
          (↑(kacWeight p 5 r₁ 1 - kacWeight p 5 r₂ 1) : AddCircle (1 : ℚ)) ∈
            spinContent (Primary.firstRow (p := p) (q := 5) hp 3 (by omega) (by omega)) := by
        rw [mem_spinContent_iff]
        exact ⟨Primary.mk ⟨r₁, 1, h1, h1', le_rfl, hp⟩, Primary.mk ⟨r₂, 1, h2, h2', le_rfl, hp⟩,
          by rw [fusionCoeff_mk_firstRow hp (by omega)]; simp [hch], by simp⟩
      have s1 := kacWeight_step_two_r p 5 1 1 (by omega) (by omega)
      rw [show (1 + 2 : ℕ) = 3 from rfl] at s1; push_cast at s1
      rintro (rfl | rfl | rfl)
      · simpa using wit 2 2 (by omega) (by omega) (by omega) (by omega)
          ((su2Channel_eq_one_iff 5 2 2 3).mpr (by omega))
      · exact (addCircle_one_eq_of_sub_int (-1 : ℤ) (by linarith) :
            (↑(kacWeight p 5 3 1 - kacWeight p 5 1 1) : AddCircle (1 : ℚ)) = ↑(2 * (p : ℚ) / 5)) ▸
          wit 3 1 (by omega) (by omega) (by omega) (by omega)
            ((su2Channel_eq_one_iff 5 3 1 3).mpr (by omega))
      · exact (addCircle_one_eq_of_sub_int (1 : ℤ)
            (by rw [← neg_sub (kacWeight p 5 3 1)]; linarith) :
            (↑(kacWeight p 5 1 1 - kacWeight p 5 3 1) : AddCircle (1 : ℚ)) =
              ↑(-(2 * (p : ℚ) / 5))) ▸
          wit 1 3 (by omega) (by omega) (by omega) (by omega)
            ((su2Channel_eq_one_iff 5 1 3 3).mpr (by omega))
  rw [hgen]
  have h5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have h0 : p % 5 ≠ 0 := fun hz ↦ by
      have := Nat.le_of_dvd zero_lt_one (hp5 ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz) dvd_rfl)
      omega
    omega
  set k := p / 5
  have hp_eq : (p : ℚ) = 5 * (k : ℚ) + ((p % 5 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod p 5).symm
  have step (r : ℚ) (n : ℤ) (hn : 2 * (p : ℚ) / 5 - r = n) :
      ({0, ↑(2 * (p : ℚ) / 5), ↑(-(2 * (p : ℚ) / 5))} : Set (AddCircle (1 : ℚ))) =
        {0, ↑r, ↑(-r)} := by
    have e1 : (↑(2 * (p : ℚ) / 5) : AddCircle (1 : ℚ)) = ↑r := addCircle_one_eq_of_sub_int n hn
    have e2 : (↑(-(2 * (p : ℚ) / 5)) : AddCircle (1 : ℚ)) = ↑(-r) :=
      addCircle_one_eq_of_sub_int (-n) (by push_cast; linarith)
    rw [e1, e2]
  have step' (r : ℚ) (n : ℤ) (hn : 2 * (p : ℚ) / 5 + r = n) :
      ({0, ↑(2 * (p : ℚ) / 5), ↑(-(2 * (p : ℚ) / 5))} : Set (AddCircle (1 : ℚ))) =
        {0, ↑r, ↑(-r)} := by
    rw [step (-r) n (by linarith)]
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg]; tauto
  rcases h5 with h | h | h | h <;> (rw [h]; split_ifs <;> try (exfalso; omega))
  · have hs := step (2 / 5) (2 * k) (by rw [hp_eq, h]; push_cast; ring)
    rwa [show -(2 / 5 : ℚ) = -2 / 5 by ring] at hs
  · have hs := step' (1 / 5) (2 * k + 1) (by rw [hp_eq, h]; push_cast; ring)
    rwa [show -(1 / 5 : ℚ) = -1 / 5 by ring] at hs
  · have hs := step (1 / 5) (2 * k + 1) (by rw [hp_eq, h]; push_cast; ring)
    rwa [show -(1 / 5 : ℚ) = -1 / 5 by ring] at hs
  · have hs := step' (2 / 5) (2 * k + 2) (by rw [hp_eq, h]; push_cast; ring)
    rwa [show -(2 / 5 : ℚ) = -2 / 5 by ring] at hs

/-- Eq. (33) (`minimalmodelRGflow.tex:591`) and Table 6: spin content of $\mathcal{H}_{L_{(4, 1)}}$
in $\mathcal{M}(p, 5)$ for $p \ge 3$ coprime to $5$. -/
theorem spinContent_M_p_5_L41 {p : ℕ} (hp : 3 ≤ p) (hp5 : Nat.Coprime p 5) :
    spinContent (Primary.firstRow (p := p) (q := 5) (by omega) 4 (by omega) (by omega)) =
      if Odd p then {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)} else {0, ↑(1 / 2 : ℚ)} := by
  rw [← Primary.z2Line_def (p := p) (q := 5) (by omega) (by omega)]
  rcases Nat.even_or_odd p with hp_ev | hp_odd
  · simp [Nat.not_odd_iff_even.mpr hp_ev,
      spinContent_z2Line_nonanomalous hp5 hp (by omega) (Or.inl hp_ev)]
  · simp [hp_odd, spinContent_z2Line_anomalous hp5 hp (by omega) hp_odd (by decide)]

/-- In $\mathcal{M}(2, 5)$, $L_{(4, 1)} = L_{(1, 1)}$, so its spin content collapses to $\{0\}$. -/
theorem spinContent_M_2_5_L41 :
    spinContent (Primary.firstRow (p := 2) (q := 5) le_rfl 4 (by omega) (by omega)) =
      {(0 : AddCircle (1 : ℚ))} := by
  rw [← Primary.z2Line_def le_rfl (by omega), Primary.z2Line_eq_vac_of_p_eq_two,
    spinContent_vac (by decide) le_rfl (by omega)]

/-- Table 6: explicit verification of all $8 \times 3$ spin contents
for $p \in \{2, 3, 4, 6, 7, 8, 9, 11\}$. -/
theorem table4_values :
    let sc (p : ℕ) (hp : 2 ≤ p) (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r < 5) :=
      spinContent (Primary.firstRow (q := 5) hp r hr1 hr5)
    (sc 2 (by omega) 2 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} ∧
     sc 2 (by omega) 3 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} ∧
     sc 2 (by omega) 4 (by omega) (by omega) = {0}) ∧
    (sc 3 (by omega) 2 (by omega) (by omega) = {↑(1 / 20 : ℚ), ↑(-1 / 20 : ℚ),
       ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ), ↑(9 / 20 : ℚ), ↑(-9 / 20 : ℚ)} ∧
     sc 3 (by omega) 3 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} ∧
     sc 3 (by omega) 4 (by omega) (by omega) = {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)}) ∧
    (sc 4 (by omega) 2 (by omega) (by omega) = {0, ↑(1 / 10 : ℚ), ↑(-1 / 10 : ℚ),
       ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ), ↑(1 / 2 : ℚ)} ∧
     sc 4 (by omega) 3 (by omega) (by omega) = {0, ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ)} ∧
     sc 4 (by omega) 4 (by omega) (by omega) = {0, ↑(1 / 2 : ℚ)}) ∧
    (sc 6 (by omega) 2 (by omega) (by omega) = {0, ↑(1 / 10 : ℚ), ↑(-1 / 10 : ℚ),
       ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ), ↑(1 / 2 : ℚ)} ∧
     sc 6 (by omega) 3 (by omega) (by omega) = {0, ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ)} ∧
     sc 6 (by omega) 4 (by omega) (by omega) = {0, ↑(1 / 2 : ℚ)}) ∧
    (sc 7 (by omega) 2 (by omega) (by omega) = {↑(1 / 20 : ℚ), ↑(-1 / 20 : ℚ),
       ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ), ↑(9 / 20 : ℚ), ↑(-9 / 20 : ℚ)} ∧
     sc 7 (by omega) 3 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} ∧
     sc 7 (by omega) 4 (by omega) (by omega) = {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)}) ∧
    (sc 8 (by omega) 2 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ),
       ↑(3 / 10 : ℚ), ↑(-3 / 10 : ℚ), ↑(1 / 2 : ℚ)} ∧
     sc 8 (by omega) 3 (by omega) (by omega) = {0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ)} ∧
     sc 8 (by omega) 4 (by omega) (by omega) = {0, ↑(1 / 2 : ℚ)}) ∧
    (sc 9 (by omega) 2 (by omega) (by omega) = {↑(3 / 20 : ℚ), ↑(-3 / 20 : ℚ),
       ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ), ↑(7 / 20 : ℚ), ↑(-7 / 20 : ℚ)} ∧
     sc 9 (by omega) 3 (by omega) (by omega) = {0, ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ)} ∧
     sc 9 (by omega) 4 (by omega) (by omega) = {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)}) ∧
    (sc 11 (by omega) 2 (by omega) (by omega) = {↑(3 / 20 : ℚ), ↑(-3 / 20 : ℚ),
       ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ), ↑(7 / 20 : ℚ), ↑(-7 / 20 : ℚ)} ∧
     sc 11 (by omega) 3 (by omega) (by omega) = {0, ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ)} ∧
     sc 11 (by omega) 4 (by omega) (by omega) = {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)}) := by
  intro sc
  refine ⟨⟨spinContent_M_2_5_L21, ?_, spinContent_M_2_5_L41⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sc]; rw [spinContent_M_p_5_L31 (by omega) (by decide)]; norm_num
  all_goals
    dsimp only [sc]
    refine ⟨?_, ?_, ?_⟩ <;>
      [rw [spinContent_M_p_5_L21 (by omega) (by decide)];
       rw [spinContent_M_p_5_L31 (by omega) (by decide)];
       rw [spinContent_M_p_5_L41 (by omega) (by decide)]] <;> norm_num [Nat.odd_iff]

private lemma coe_div20_eq_iff (a b : ℤ) :
    (((a : ℚ) / 20 : ℚ) : AddCircle (1 : ℚ)) = (((b : ℚ) / 20 : ℚ) : AddCircle (1 : ℚ)) ↔
      a % 20 = b % 20 := by
  rw [addCircle_one_coe_eq_iff]; constructor
  · rintro ⟨n, hn⟩
    have : a - b = 20 * n := by exact_mod_cast (by linarith : (a : ℚ) - b = 20 * n)
    omega
  · intro hm; refine ⟨(a - b) / 20, ?_⟩
    have hQ : (a : ℚ) - b = 20 * (((a - b) / 20 : ℤ) : ℚ) := by
      exact_mod_cast (by omega : a - b = 20 * ((a - b) / 20))
    linarith

private lemma spinContent_M_p_5_L21_eq_iff {p₁ p₂ : ℕ} (hp1 : 3 ≤ p₁) (hp2 : 3 ≤ p₂)
    (hc1 : Nat.Coprime p₁ 5) (hc2 : Nat.Coprime p₂ 5) :
    spinContent (Primary.firstRow (p := p₁) (q := 5) (by omega) 2 (by omega) (by omega)) =
        spinContent (Primary.firstRow (p := p₂) (q := 5) (by omega) 2 (by omega) (by omega)) ↔
      p₁ % 10 = p₂ % 10 ∨ p₁ % 10 + p₂ % 10 = 10 := by
  rw [spinContent_M_p_5_L21 hp1 hc1, spinContent_M_p_5_L21 hp2 hc2]
  let g : ℤ → AddCircle (1 : ℚ) := fun a ↦ (((a : ℚ) / 20 : ℚ) : AddCircle (1 : ℚ))
  have hS37 : ({↑(1 / 20 : ℚ), ↑(-1 / 20 : ℚ), ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ),
      ↑(9 / 20 : ℚ), ↑(-9 / 20 : ℚ)} : Set (AddCircle (1 : ℚ))) =
      {g 1, g (-1), g 5, g (-5), g 9, g (-9)} := by norm_num [g]
  have hS46 : ({0, ↑(1 / 10 : ℚ), ↑(-1 / 10 : ℚ), ↑(2 / 5 : ℚ), ↑(-2 / 5 : ℚ),
      ↑(1 / 2 : ℚ)} : Set (AddCircle (1 : ℚ))) =
      {g 0, g 2, g (-2), g 8, g (-8), g 10} := by norm_num [g]
  have hS28 : ({0, ↑(1 / 5 : ℚ), ↑(-1 / 5 : ℚ), ↑(3 / 10 : ℚ), ↑(-3 / 10 : ℚ),
      ↑(1 / 2 : ℚ)} : Set (AddCircle (1 : ℚ))) =
      {g 0, g 4, g (-4), g 6, g (-6), g 10} := by norm_num [g]
  have hS19 : ({↑(3 / 20 : ℚ), ↑(-3 / 20 : ℚ), ↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ),
      ↑(7 / 20 : ℚ), ↑(-7 / 20 : ℚ)} : Set (AddCircle (1 : ℚ))) =
      {g 3, g (-3), g 5, g (-5), g 7, g (-7)} := by norm_num [g]
  rw [hS37, hS46, hS28, hS19]
  have hg (a b : ℤ) : g a = g b ↔ a % 20 = b % 20 := coe_div20_eq_iff a b
  have n1_46 : g 1 ∉ ({g 0, g 2, g (-2), g 8, g (-8), g 10} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have n1_28 : g 1 ∉ ({g 0, g 4, g (-4), g 6, g (-6), g 10} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have n1_19 : g 1 ∉ ({g 3, g (-3), g 5, g (-5), g 7, g (-7)} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have n2_28 : g 2 ∉ ({g 0, g 4, g (-4), g 6, g (-6), g 10} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have n2_19 : g 2 ∉ ({g 3, g (-3), g 5, g (-5), g 7, g (-7)} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have n4_19 : g 4 ∉ ({g 3, g (-3), g 5, g (-5), g 7, g (-7)} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hg]; decide
  have d37_46 : ({g 1, g (-1), g 5, g (-5), g 9, g (-9)} : Set _) ≠
      {g 0, g 2, g (-2), g 8, g (-8), g 10} :=
    fun h ↦ n1_46 ((Set.ext_iff.mp h (g 1)).mp (by simp))
  have d37_28 : ({g 1, g (-1), g 5, g (-5), g 9, g (-9)} : Set _) ≠
      {g 0, g 4, g (-4), g 6, g (-6), g 10} :=
    fun h ↦ n1_28 ((Set.ext_iff.mp h (g 1)).mp (by simp))
  have d37_19 : ({g 1, g (-1), g 5, g (-5), g 9, g (-9)} : Set _) ≠
      {g 3, g (-3), g 5, g (-5), g 7, g (-7)} :=
    fun h ↦ n1_19 ((Set.ext_iff.mp h (g 1)).mp (by simp))
  have d46_28 : ({g 0, g 2, g (-2), g 8, g (-8), g 10} : Set _) ≠
      {g 0, g 4, g (-4), g 6, g (-6), g 10} :=
    fun h ↦ n2_28 ((Set.ext_iff.mp h (g 2)).mp (by simp))
  have d46_19 : ({g 0, g 2, g (-2), g 8, g (-8), g 10} : Set _) ≠
      {g 3, g (-3), g 5, g (-5), g 7, g (-7)} :=
    fun h ↦ n2_19 ((Set.ext_iff.mp h (g 2)).mp (by simp))
  have d28_19 : ({g 0, g 4, g (-4), g 6, g (-6), g 10} : Set _) ≠
      {g 3, g (-3), g 5, g (-5), g 7, g (-7)} :=
    fun h ↦ n4_19 ((Set.ext_iff.mp h (g 4)).mp (by simp))
  have m1 := mod_ten_mem_coprime_five hc1; have m2 := mod_ten_mem_coprime_five hc2
  constructor
  · intro heq
    split_ifs at heq with a1 b1 a2 b2 c1 c2 d1 d2 <;> try omega
    all_goals
      first
      | exact absurd heq d37_46
      | exact absurd heq.symm d37_46
      | exact absurd heq d37_28
      | exact absurd heq.symm d37_28
      | exact absurd heq d37_19
      | exact absurd heq.symm d37_19
      | exact absurd heq d46_28
      | exact absurd heq.symm d46_28
      | exact absurd heq d46_19
      | exact absurd heq.symm d46_19
      | exact absurd heq d28_19
      | exact absurd heq.symm d28_19
  · intro hmod; split_ifs <;> first | rfl | omega

/-- Constraint equivalence in $\mathcal{M}(p, 5)$ ($p \ge 3$, $\gcd(p, 5) = 1$,
Section 4.3, `minimalmodelRGflow.tex:595`): matching quantum dimensions (via $d_{(2, 1)}$ alone
or all $d_{(r, 1)}$), matching defect spin contents (via $\mathcal{H}_{L_{(2, 1)}}$ alone or all
$\mathcal{H}_{L_{(r, 1)}}$), and $p_1 \equiv \pm p_2 \pmod{10}$ are all equivalent. -/
theorem M_p_5_qdim_eq_iff_spinContent_eq {p₁ p₂ : ℕ} (hp1 : 3 ≤ p₁) (hp2 : 3 ≤ p₂)
    (hc1 : Nat.Coprime p₁ 5) (hc2 : Nat.Coprime p₂ 5) :
    ((∀ r (hr1 : 1 ≤ r) (hr5 : r < 5),
        qdim (p := p₁) (q := 5) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hr5) =
          qdim (p := p₂) (q := 5) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hr5)) ↔
      (qdim (p := p₁) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega)) =
        qdim (p := p₂) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega)))) ∧
    ((qdim (p := p₁) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega)) =
        qdim (p := p₂) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega))) ↔
      spinContent (Primary.firstRow (p := p₁) (q := 5) (by omega) 2 (by omega) (by omega)) =
        spinContent (Primary.firstRow (p := p₂) (q := 5) (by omega) 2 (by omega) (by omega))) ∧
    ((spinContent (Primary.firstRow (p := p₁) (q := 5) (by omega) 2 (by omega) (by omega)) =
        spinContent (Primary.firstRow (p := p₂) (q := 5) (by omega) 2 (by omega) (by omega))) ↔
      (∀ r (hr1 : 1 ≤ r) (hr5 : r < 5),
        spinContent (Primary.firstRow (p := p₁) (q := 5) (by omega) r hr1 hr5) =
          spinContent (Primary.firstRow (p := p₂) (q := 5) (by omega) r hr1 hr5))) ∧
    ((spinContent (Primary.firstRow (p := p₁) (q := 5) (by omega) 2 (by omega) (by omega)) =
        spinContent (Primary.firstRow (p := p₂) (q := 5) (by omega) 2 (by omega) (by omega))) ↔
      (p₁ % 10 = p₂ % 10 ∨ p₁ % 10 + p₂ % 10 = 10)) := by
  have hqd_iff :
      qdim (p := p₁) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega)) =
        qdim (p := p₂) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 2 (by omega) (by omega)) ↔
        p₁ % 10 = p₂ % 10 ∨ p₁ % 10 + p₂ % 10 = 10 :=
    qdim_two_one_eq_iff (by omega) (by omega) (by omega) hc1 hc2
  have hsc_iff := spinContent_M_p_5_L21_eq_iff hp1 hp2 hc1 hc2
  refine ⟨⟨fun h ↦ h 2 (by omega) (by omega), fun h2 r hr1 hr5 ↦ ?_⟩,
    hqd_iff.trans hsc_iff.symm, ⟨fun h2 r hr1 hr5 ↦ ?_, fun h ↦ h 2 (by omega) (by omega)⟩,
    hsc_iff⟩
  · have hmod := hqd_iff.mp h2
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
    · rw [show Primary.firstRow (p := p₁) (q := 5) (by omega) 1 hr1 hr5 =
          Primary.vac (by omega) (by omega) from rfl,
        show Primary.firstRow (p := p₂) (q := 5) (by omega) 1 hr1 hr5 =
          Primary.vac (by omega) (by omega) from rfl,
        qdim_vac hc1 (by omega) (by omega), qdim_vac hc2 (by omega) (by omega)]
    · exact h2
    · rw [qdim_firstRow_three_M_p_5 (by omega) hc1, qdim_firstRow_three_M_p_5 (by omega) hc2]
      split_ifs <;> first | rfl | omega
    · rw [qdim_firstRow_four_M_p_5 (by omega) hc1, qdim_firstRow_four_M_p_5 (by omega) hc2]
      simp only [Nat.even_iff]; split_ifs <;> first | rfl | omega
  · have hmod := hsc_iff.mp h2
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
    · rw [show Primary.firstRow (p := p₁) (q := 5) (by omega) 1 hr1 hr5 =
          Primary.vac (by omega) (by omega) from rfl,
        show Primary.firstRow (p := p₂) (q := 5) (by omega) 1 hr1 hr5 =
          Primary.vac (by omega) (by omega) from rfl,
        spinContent_vac hc1 (by omega) (by omega), spinContent_vac hc2 (by omega) (by omega)]
    · exact h2
    · rw [spinContent_M_p_5_L31 (by omega) hc1, spinContent_M_p_5_L31 (by omega) hc2]
      split_ifs <;> first | rfl | omega
    · rw [spinContent_M_p_5_L41 hp1 hc1, spinContent_M_p_5_L41 hp2 hc2]
      simp only [Nat.odd_iff]; split_ifs <;> first | rfl | omega

/-! ### Fibonacci Subring, $\mathcal{M}(2, 5)$ Collapse, and Half-Integer $k = 3/2$ Flows -/

/-- Embedding of `Bool` into `Primary p 5` picking out the Fibonacci subring
$\{L_{(1, 1)}, L_{(3, 1)}\}$. -/
def fibSubringMap (p : ℕ) (hp : 2 ≤ p) : Bool → Primary p 5
  | false => Primary.vac hp (by omega)
  | true => Primary.firstRow hp 3 (by omega) (by omega)

theorem fibSubringMap_def (p : ℕ) (hp : 2 ≤ p) :
    fibSubringMap p hp = fun b ↦ match b with
      | false => Primary.vac hp (by omega)
      | true => Primary.firstRow hp 3 (by omega) (by omega) := by
  unfold fibSubringMap; rfl

@[simp]
theorem fibSubringMap_false (p : ℕ) (hp : 2 ≤ p) :
    fibSubringMap p hp false = Primary.vac hp (by omega) := by unfold fibSubringMap; rfl

@[simp]
theorem fibSubringMap_true (p : ℕ) (hp : 2 ≤ p) :
    fibSubringMap p hp true = Primary.firstRow hp 3 (by omega) (by omega) := by
  unfold fibSubringMap; rfl

private lemma fibIdx_bounds (b : Bool) : 1 ≤ (if b then 3 else 1) ∧ (if b then 3 else 1) < 5 := by
  cases b <;> decide

private lemma fibSubringMap_eq_firstRow {p : ℕ} (hp : 2 ≤ p) (b : Bool) :
    fibSubringMap p hp b =
      Primary.firstRow hp (if b then 3 else 1) (fibIdx_bounds b).1 (fibIdx_bounds b).2 := by
  cases b <;> [rw [fibSubringMap_false, Primary.vac_eq_mk, Primary.firstRow_def]; rfl]; congr 1

private lemma fusionCoeff_firstRow_five_odd {p : ℕ} (hp : 2 ≤ p) (a b d : Bool) :
    fusionCoeff (fibSubringMap p hp a) (fibSubringMap p hp b) (fibSubringMap p hp d) =
      su2Channel 5 (if a then 3 else 1) (if b then 3 else 1) (if d then 3 else 1) := by
  rw [fibSubringMap_eq_firstRow hp a, fibSubringMap_eq_firstRow hp b,
    fibSubringMap_eq_firstRow hp d, Primary.firstRow_def, Primary.firstRow_def,
    fusionCoeff_mk_firstRow hp (by omega)]
  have hev : su2Channel 5 (if a then 3 else 1) (if b then 3 else 1)
      (5 - if d then 3 else 1) = 0 := by cases a <;> cases b <;> cases d <;> decide
  simp [hev]

private lemma M_p_5_fibonacci_fusion_aux {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (fibSubringMap p hp) ∧
      (∀ a b : Bool, ∀ c : Primary p 5,
        fusionCoeff (fibSubringMap p hp a) (fibSubringMap p hp b) c ≠ 0 →
          ∃ d : Bool, c = fibSubringMap p hp d) ∧
      (∀ a b d : Bool,
        fusionCoeff (fibSubringMap p hp a) (fibSubringMap p hp b) (fibSubringMap p hp d) =
          CategoryTheory.ModularFusionRing.fibonacci.fusion a b d) ∧
      (∀ i j k : CategoryTheory.sl2AdjointSet 1,
        fusionCoeff (fibSubringMap p hp (CategoryTheory.sl2AdjointSet1EquivBool i))
            (fibSubringMap p hp (CategoryTheory.sl2AdjointSet1EquivBool j))
            (fibSubringMap p hp (CategoryTheory.sl2AdjointSet1EquivBool k)) =
          (CategoryTheory.sl2ModularFusionRing 3).fusion i.1 j.1 k.1) := by
  refine ⟨fun a b hab ↦ by
      cases a <;> cases b <;> try rfl
      all_goals
        exfalso; simp only [fibSubringMap_false, fibSubringMap_true, Primary.vac_eq_mk,
          Primary.firstRow_def, Primary.mk_eq_iff] at hab
        rcases hab with h | h <;>
          (have := congrArg KacIdx.r h; simp only [KacIdx.vac_r, KacIdx.flip_r] at this; omega),
    fun a b c hne ↦ ?_,
    fun a b d ↦ by
      rw [fusionCoeff_firstRow_five_odd hp]; cases a <;> cases b <;> cases d <;> rfl,
    fun i j k ↦ ?_⟩
  · rw [fibSubringMap_eq_firstRow hp a, fibSubringMap_eq_firstRow hp b] at hne
    rcases fusionCoeff_firstRow_closed hp (by omega) _ _ _ _ _ _ c hne with ⟨r₃, _, _, rfl⟩
    rw [Primary.firstRow_def, Primary.firstRow_def, fusionCoeff_mk_firstRow hp (by omega)] at hne
    rcases (show r₃ = 1 ∨ r₃ = 3 ∨ r₃ = 2 ∨ r₃ = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · by_cases hp2 : p = 2
      · subst hp2; refine ⟨true, ?_⟩
        rw [fibSubringMap_true, Primary.firstRow_def, Primary.firstRow_def, Primary.mk_eq_iff]
        right; ext <;> simp [KacIdx.flip_r, KacIdx.flip_s]
      · have hc : su2Channel 5 (if a then 3 else 1) (if b then 3 else 1) 2 = 0 := by
          cases a <;> cases b <;> decide
        simp [hc, show 1 + 1 ≠ p by omega] at hne
    · by_cases hp2 : p = 2
      · subst hp2; refine ⟨false, ?_⟩
        rw [fibSubringMap_false, Primary.vac_eq_mk, Primary.firstRow_def, Primary.mk_eq_iff]
        right; ext <;> simp [KacIdx.flip_r, KacIdx.flip_s, KacIdx.vac_r, KacIdx.vac_s]
      · have hc : su2Channel 5 (if a then 3 else 1) (if b then 3 else 1) 4 = 0 := by
          cases a <;> cases b <;> decide
        simp [hc, show 1 + 1 ≠ p by omega] at hne
  · have hidx (x : CategoryTheory.sl2AdjointSet 1) :
        (⟨(if CategoryTheory.sl2AdjointSet1EquivBool x then 3 else 1) - 1,
          by cases CategoryTheory.sl2AdjointSet1EquivBool x <;> decide⟩ :
          CategoryTheory.sl2Alcove 3) = x.1 := by
      rcases x with ⟨x, hx⟩; have hx' := CategoryTheory.mem_sl2AdjointSet_iff.mp hx
      fin_cases x <;> first | rfl | (rcases hx' with ⟨m, hm⟩; dsimp at hm; omega)
    rw [CategoryTheory.sl2ModularFusionRing_fusion, fusionCoeff_firstRow_five_odd hp,
      su2Channel_eq_sl2Fusion (by omega : 2 ≤ 5) _ _ _ (fibIdx_bounds _).1 (fibIdx_bounds _).2
        (fibIdx_bounds _).1 (fibIdx_bounds _).2 (fibIdx_bounds _).1 (fibIdx_bounds _).2,
      hidx i, hidx j, hidx k]

/-- Fibonacci fusion subring in $\mathcal{M}(p, 5)$ ($p \ge 3$): $\{L_{(1, 1)}, L_{(3, 1)}\}$ is
closed under fusion and agrees with `CategoryTheory.ModularFusionRing.fibonacci.fusion` and with
`CategoryTheory.sl2ModularFusionRing 3` on `sl2AdjointSet 1` via `sl2AdjointSet1EquivBool`. -/
theorem M_p_5_fibonacci_fusion {p : ℕ} (hp : 3 ≤ p) :
    Function.Injective (fibSubringMap p (by omega)) ∧
      (∀ a b : Bool, ∀ c : Primary p 5,
        fusionCoeff (fibSubringMap p (by omega) a) (fibSubringMap p (by omega) b) c ≠ 0 →
          ∃ d : Bool, c = fibSubringMap p (by omega) d) ∧
      (∀ a b d : Bool,
        fusionCoeff (fibSubringMap p (by omega) a) (fibSubringMap p (by omega) b)
            (fibSubringMap p (by omega) d) =
          CategoryTheory.ModularFusionRing.fibonacci.fusion a b d) ∧
      (∀ i j k : CategoryTheory.sl2AdjointSet 1,
        fusionCoeff (fibSubringMap p (by omega) (CategoryTheory.sl2AdjointSet1EquivBool i))
            (fibSubringMap p (by omega) (CategoryTheory.sl2AdjointSet1EquivBool j))
            (fibSubringMap p (by omega) (CategoryTheory.sl2AdjointSet1EquivBool k)) =
          (CategoryTheory.sl2ModularFusionRing 3).fusion i.1 j.1 k.1) :=
  M_p_5_fibonacci_fusion_aux (by omega)

/-- In $\mathcal{M}(2, 5)$ (Lee--Yang minimal model), the two identified primaries still realize
the Fibonacci fusion ring. -/
theorem M_2_5_leeYang_fibonacci_fusion :
    Function.Injective (fibSubringMap 2 le_rfl) ∧
      (∀ a b : Bool, ∀ c : Primary 2 5,
        fusionCoeff (fibSubringMap 2 le_rfl a) (fibSubringMap 2 le_rfl b) c ≠ 0 →
          ∃ d : Bool, c = fibSubringMap 2 le_rfl d) ∧
      (∀ a b d : Bool,
        fusionCoeff (fibSubringMap 2 le_rfl a) (fibSubringMap 2 le_rfl b)
            (fibSubringMap 2 le_rfl d) =
          CategoryTheory.ModularFusionRing.fibonacci.fusion a b d) :=
  ⟨(M_p_5_fibonacci_fusion_aux le_rfl).1, (M_p_5_fibonacci_fusion_aux le_rfl).2.1,
    (M_p_5_fibonacci_fusion_aux le_rfl).2.2.1⟩

/-- In $\mathcal{M}(2, 5)$, $L_{(4, 1)} = L_{(1, 1)}$, $L_{(3, 1)} = L_{(2, 1)}$, and there are
only two distinct primaries. -/
theorem M_2_5_identifications :
    Primary.firstRow (p := 2) (q := 5) le_rfl 4 (by omega) (by omega) =
        Primary.vac le_rfl (by omega) ∧
      Primary.firstRow (p := 2) (q := 5) le_rfl 3 (by omega) (by omega) =
        Primary.firstRow (p := 2) (q := 5) le_rfl 2 (by omega) (by omega) ∧
      Primary.vac (p := 2) (q := 5) le_rfl (by omega) ≠
        Primary.firstRow (p := 2) (q := 5) le_rfl 2 (by omega) (by omega) ∧
      Fintype.card (Primary 2 5) = 2 := by
  refine ⟨?_, ?_, ?_, by rw [card_primary (by decide)]⟩
  · rw [← Primary.z2Line_def, Primary.z2Line_eq_vac_of_p_eq_two]
  · rw [Primary.firstRow_def, Primary.firstRow_def, Primary.mk_eq_iff]
    right; ext <;> simp [KacIdx.flip_r, KacIdx.flip_s]
  · intro h; rw [Primary.vac_eq_mk, Primary.firstRow_def, Primary.mk_eq_iff] at h
    rcases h with h | h <;>
      (have := congrArg KacIdx.r h; simp only [KacIdx.vac_r, KacIdx.flip_r] at this; omega)

/-- The flow $\mathcal{M}(8, 5) \to \mathcal{M}(2, 5)$ ($k = 1, I = 3$) induced by
$\phi_{(1, 3)}$ ($h_{1, 3} = 1/4 < 1$): decreases $c_{\mathrm{eff}}$, matches $d_{(r, 1)}$, keeps
IR spin contents inside UV spin contents, and loses the nontrivial non-anomalous $\mathbb{Z}_2$
symmetry in the infrared. -/
theorem M_8_5_to_M_2_5_example :
    effCentralCharge 2 5 < effCentralCharge 8 5 ∧ kacWeight 8 5 1 3 = 1 / 4 ∧
      (∀ r (hr1 : 1 ≤ r) (hr5 : r < 5),
        CommutesWithPrimary (p := 8) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) r hr1 hr5)
          (Primary.firstCol (by omega) 3 (by omega) (by omega))) ∧
      (∀ r (hr1 : 1 ≤ r) (hr5 : r < 5),
        qdim (p := 8) (q := 5) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hr5) =
          qdim (p := 2) (q := 5) (by omega) (by omega) (Primary.firstRow (by omega) r hr1 hr5)) ∧
      (∀ r (hr1 : 1 ≤ r) (hr5 : r < 5),
        spinContent (Primary.firstRow (p := 2) (q := 5) (by omega) r hr1 hr5) ⊆
          spinContent (Primary.firstRow (p := 8) (q := 5) (by omega) r hr1 hr5)) ∧
      (Primary.z2Line (p := 8) (q := 5) (by omega) (by omega) ≠ Primary.vac (by omega) (by omega) ∧
        qdim (p := 8) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1 ∧
        (∃ u : Primary 8 5, u.z2Charge (by decide) = 1)) ∧
      (Primary.z2Line (p := 2) (q := 5) (by omega) (by omega) = Primary.vac (by omega) (by omega) ∧
        (∀ u : Primary 2 5, u.z2Charge (by decide) = 0) ∧ Fintype.card (Primary 2 5) = 2) := by
  refine ⟨effCentralCharge_uv_gt_ir (k := 1) (q := 5) (I := 3) le_rfl (by omega) (by omega)
      (by omega), by norm_num [kacWeight_def],
    fun r hr1 hr5 ↦ commutesWithPrimary_firstRow_firstCol_odd (by decide) (by omega) (by omega)
      r hr1 hr5 1 (by omega),
    fun r hr1 hr5 ↦ qdim_firstRow_rg_invariant (k := 1) (q := 5) (I := 3) (r := r) le_rfl
      (by omega) (by omega) (by decide) (by omega) hr1 hr5, ?_,
    ⟨Primary.z2Line_ne_vac (by omega) (by omega),
      qdim_z2Line_eq_one (by decide) (by omega) (by omega) (Or.inl ⟨4, rfl⟩),
      ⟨Primary.firstCol (by omega) 2 (by omega) (by omega), by
        rw [Primary.firstCol_def, Primary.z2Charge_mk, kacZ2Charge_def]; decide⟩⟩,
    ⟨Primary.z2Line_eq_vac_of_p_eq_two (by omega),
      fun u ↦ Primary.z2Charge_eq_zero_of_p_eq_two (by decide) u,
      M_2_5_identifications.2.2.2⟩⟩
  intro r hr1 hr5
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
  · rw [show Primary.firstRow (p := 2) (q := 5) (by omega) 1 hr1 hr5 =
        Primary.vac (by omega) (by omega) from rfl,
      show Primary.firstRow (p := 8) (q := 5) (by omega) 1 hr1 hr5 =
        Primary.vac (by omega) (by omega) from rfl,
      spinContent_vac (by decide) (by omega) (by omega),
      spinContent_vac (by decide) (by omega) (by omega)]
  · rw [spinContent_M_2_5_L21, spinContent_M_p_5_L21 (by omega) (by decide)]
    norm_num; intro x hx; rcases hx with rfl | rfl | rfl <;> simp
  · rw [spinContent_M_p_5_L31 (by omega) (by decide), spinContent_M_p_5_L31 (by omega) (by decide)]
    norm_num
  · rw [spinContent_M_2_5_L41, spinContent_M_p_5_L41 (by omega) (by decide)]; norm_num [Nat.odd_iff]

private lemma commutesWithPrimary_firstRow_odd {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) (hr_odd : Odd r) (s : ℕ) (hs1 : 1 ≤ s)
    (hsp : s < p) :
    CommutesWithPrimary hp hq (Primary.firstRow hp r hr1 hrq)
      (Primary.firstCol hq s hs1 hsp) := by
  rw [CommutesWithPrimary_def]; intro u v
  by_cases h0 : fusionCoeff (Primary.firstCol hq s hs1 hsp) u v = 0
  · simp [h0]
  · induction u using Primary.ind with | h x => induction v using Primary.ind with | h y =>
    let a : KacIdx p q := ⟨1, s, le_rfl, by omega, hs1, hsp⟩
    rw [show Primary.firstCol hq s hs1 hsp = Primary.mk a from by rw [Primary.firstCol_def],
      fusionCoeff_mk] at h0
    have := rawFusion_le_one p q a x y; have := rawFusion_le_one p q a x y.flip
    have ex (w : KacIdx p q) (hw : rawFusion p q a x w = 1) (hyw : Primary.mk y = Primary.mk w) :
        verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk y) =
          verlindeAction hp hq (Primary.firstRow hp r hr1 hrq) (Primary.mk x) := by
      rw [rawFusion_def] at hw
      have := su2Channel_le_one q a.r x.r w.r; have := su2Channel_le_one p a.s x.s w.s
      have hwr : su2Channel q 1 x.r w.r = 1 := by nlinarith
      rw [su2Channel_one_left x.r w.r x.hr_pos x.hr_lt] at hwr
      have har : w.r = x.r := by by_contra h; simp [ne_comm.mp h] at hwr
      rw [hyw, verlindeAction_firstRow_mk hpq hp hq r hr1 hrq,
        verlindeAction_firstRow_mk hpq hp hq r hr1 hrq, har]
      rcases hr_odd with ⟨m, rfl⟩
      have hpow (z : KacIdx p q) : (-1 : ℝ) ^ ((2 * m + 1 - 1) * z.s) = 1 :=
        neg_one_pow_eq_of_mod_two_eq (b := 0)
          (by simp [show 2 * m + 1 - 1 = 2 * m by omega, Nat.mul_mod])
      rw [hpow w, hpow x]
    rcases (show rawFusion p q a x y = 1 ∨ rawFusion p q a x y.flip = 1 by omega) with hw | hw
    · rw [ex y hw rfl, mul_comm]
    · rw [ex y.flip hw (Primary.mk_flip y).symm, mul_comm]

private lemma not_commutesWithPrimary_firstRow_even_firstCol_even {p q : ℕ} (hpq : Nat.Coprime p q)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) (hr_ev : Even r)
    (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p) (hs_ev : Even s) :
    ¬ CommutesWithPrimary (p := p) (q := q) (by omega) (by omega)
        (Primary.firstRow (by omega) r hr1 hrq) (Primary.firstCol (by omega) s hs1 hsp) := by
  intro hc; rw [CommutesWithPrimary_def] at hc
  have hv := hc (Primary.vac (by omega) (by omega)) (Primary.firstCol (by omega) s hs1 hsp)
  rw [fusionCoeff_vac_right hpq (by omega) (by omega)] at hv
  simp only [↓reduceIte, Nat.cast_one, one_mul, mul_one] at hv
  rw [Primary.firstCol_def, Primary.vac_eq_mk,
    verlindeAction_firstRow_mk hpq (by omega) (by omega) r hr1 hrq
      ⟨1, s, le_rfl, by omega, hs1, hsp⟩,
    verlindeAction_firstRow_mk hpq (by omega) (by omega) r hr1 hrq
      (KacIdx.vac (by omega) (by omega))] at hv
  simp only [KacIdx.vac_r, KacIdx.vac_s, Nat.cast_one, mul_one] at hv
  rcases hr_ev with ⟨a, rfl⟩; rcases hs_ev with ⟨b, rfl⟩
  have h1 : (-1 : ℝ) ^ ((a + a - 1) * (b + b)) = 1 := by
    rw [neg_one_pow_eq_of_mod_two_eq (b := 0)
      (by rw [Nat.mul_mod, show (b + b) % 2 = 0 by omega, mul_zero]), pow_zero]
  have h2 : (-1 : ℝ) ^ (a + a - 1) = -1 := by
    rw [neg_one_pow_eq_of_mod_two_eq (a := a + a - 1) (b := 1) (by omega), pow_one]
  rw [h1, h2, one_mul, neg_one_mul, neg_div] at hv
  have hne0 : Real.sin (Real.pi * (p : ℝ) / q * ((a + a : ℕ) : ℝ)) /
      Real.sin (Real.pi * (p : ℝ) / q) ≠ 0 := div_ne_zero
    (sin_pi_mul_coprime_ne_zero hpq hr1 hrq)
    (by simpa using sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q))
  exact hne0 (by linarith)

private lemma halfInt_q5_comm {p : ℕ} (hp : 5 ≤ p) (hp5 : Nat.Coprime p 5) :
    (CommutesWithPrimary (p := p) (q := 5) (by omega) (by omega) (Primary.vac (by omega) (by omega))
      (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
     CommutesWithPrimary (p := p) (q := 5) (by omega) (by omega)
      (Primary.firstRow (by omega) 3 (by omega) (by omega))
      (Primary.firstCol (by omega) 4 (by omega) (by omega))) ∧
    (¬ CommutesWithPrimary (p := p) (q := 5) (by omega) (by omega)
      (Primary.firstRow (by omega) 2 (by omega) (by omega))
      (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
     ¬ CommutesWithPrimary (p := p) (q := 5) (by omega) (by omega)
      (Primary.z2Line (by omega) (by omega))
      (Primary.firstCol (by omega) 4 (by omega) (by omega))) :=
  ⟨⟨commutesWithPrimary_firstRow_odd hp5 (by omega) (by omega) 1 le_rfl (by omega) ⟨0, rfl⟩
      4 (by omega) (by omega),
    commutesWithPrimary_firstRow_odd hp5 (by omega) (by omega) 3 (by omega) (by omega) ⟨1, rfl⟩
      4 (by omega) (by omega)⟩,
   ⟨not_commutesWithPrimary_firstRow_even_firstCol_even hp5 (by omega) (by omega) 2 (by omega)
      (by omega) ⟨1, rfl⟩ 4 (by omega) (by omega) ⟨2, rfl⟩,
    by rw [Primary.z2Line_def (p := p) (q := 5)]
       exact not_commutesWithPrimary_firstRow_even_firstCol_even hp5 (by omega) (by omega) 4
         (by omega) (by omega) ⟨2, rfl⟩ 4 (by omega) (by omega) ⟨2, rfl⟩⟩⟩

/-- Half-integer $k = 3/2$ flow $\mathcal{M}(8, 5) \to \mathcal{M}(7, 5)$ induced by
$\phi_{(1, 4)}$ ($J = 1$, $h_{1, 4} = 27/32 < 1$): preserves the Fibonacci subring
$\{L_{(1, 1)}, L_{(3, 1)}\}$ with $d_{(3, 1)} = -\phi^{-1}$, breaks $L_{(2, 1)}$ and
$L_{(4, 1)}$, and flips $\mathbb{Z}_2$ from non-anomalous to anomalous. -/
theorem M_8_5_to_M_7_5_halfInt_example :
    effCentralCharge 7 5 < effCentralCharge 8 5 ∧ kacWeight 8 5 1 4 = 27 / 32 ∧
      (CommutesWithPrimary (p := 8) (q := 5) (by omega) (by omega)
        (Primary.vac (by omega) (by omega)) (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
       CommutesWithPrimary (p := 8) (q := 5) (by omega) (by omega)
        (Primary.firstRow (by omega) 3 (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega))) ∧
      (¬ CommutesWithPrimary (p := 8) (q := 5) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
       ¬ CommutesWithPrimary (p := 8) (q := 5) (by omega) (by omega)
        (Primary.z2Line (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega))) ∧
      (qdim (p := 8) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 3 (by omega) (by omega)) = -Real.goldenRatio⁻¹ ∧
       qdim (p := 7) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 3 (by omega) (by omega)) = -Real.goldenRatio⁻¹ ∧
       spinContent (Primary.firstRow (p := 8) (q := 5) (by omega) 3 (by omega) (by omega)) =
         spinContent (Primary.firstRow (p := 7) (q := 5) (by omega) 3 (by omega) (by omega))) ∧
      (qdim (p := 8) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1 ∧
       spinContent (Primary.z2Line (p := 8) (q := 5) (by omega) (by omega)) = {0, ↑(1 / 2 : ℚ)} ∧
       qdim (p := 7) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = -1 ∧
       spinContent (Primary.z2Line (p := 7) (q := 5) (by omega) (by omega)) =
         {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)}) := by
  refine ⟨effCentralCharge_strictMono_left (by omega) (by omega) (by omega),
    by norm_num [kacWeight_def], (halfInt_q5_comm (p := 8) (by omega) (by decide)).1,
    (halfInt_q5_comm (p := 8) (by omega) (by decide)).2,
    ⟨by rw [qdim_firstRow_three_M_p_5 (by omega) (by decide)]; norm_num,
     by rw [qdim_firstRow_three_M_p_5 (by omega) (by decide)]; norm_num,
     by rw [spinContent_M_p_5_L31 (by omega) (by decide),
          spinContent_M_p_5_L31 (by omega) (by decide)]; norm_num⟩,
    ⟨qdim_z2Line_eq_one (by decide) (by omega) (by omega) (Or.inl ⟨4, rfl⟩),
     spinContent_z2Line_nonanomalous (by decide) (by omega) (by omega) (Or.inl ⟨4, rfl⟩),
     qdim_z2Line_eq_neg_one (by decide) (by omega) (by omega) ⟨3, rfl⟩ (by decide),
     spinContent_z2Line_anomalous (by decide) (by omega) (by omega) ⟨3, rfl⟩ (by decide)⟩⟩

/-- Half-integer $k = 3/2$ flow $\mathcal{M}(9, 5) \to \mathcal{M}(6, 5)$ induced by
$\phi_{(1, 4)}$ ($J = 3$, $h_{1, 4} = 7/12 < 1$): preserves the Fibonacci subring
$\{L_{(1, 1)}, L_{(3, 1)}\}$ in the distinct class $d_{(3, 1)} = \phi \neq -\phi^{-1}$,
breaks $L_{(2, 1)}$ and $L_{(4, 1)}$, and flips $\mathbb{Z}_2$ from anomalous to
non-anomalous. -/
theorem M_9_5_to_M_6_5_halfInt_example :
    effCentralCharge 6 5 < effCentralCharge 9 5 ∧ kacWeight 9 5 1 4 = 7 / 12 ∧
      (CommutesWithPrimary (p := 9) (q := 5) (by omega) (by omega)
        (Primary.vac (by omega) (by omega)) (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
       CommutesWithPrimary (p := 9) (q := 5) (by omega) (by omega)
        (Primary.firstRow (by omega) 3 (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega))) ∧
      (¬ CommutesWithPrimary (p := 9) (q := 5) (by omega) (by omega)
        (Primary.firstRow (by omega) 2 (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega)) ∧
       ¬ CommutesWithPrimary (p := 9) (q := 5) (by omega) (by omega)
        (Primary.z2Line (by omega) (by omega))
        (Primary.firstCol (by omega) 4 (by omega) (by omega))) ∧
      (qdim (p := 9) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 3 (by omega) (by omega)) = Real.goldenRatio ∧
       qdim (p := 6) (q := 5) (by omega) (by omega)
          (Primary.firstRow (by omega) 3 (by omega) (by omega)) = Real.goldenRatio ∧
       Real.goldenRatio ≠ -Real.goldenRatio⁻¹ ∧
       spinContent (Primary.firstRow (p := 9) (q := 5) (by omega) 3 (by omega) (by omega)) =
         spinContent (Primary.firstRow (p := 6) (q := 5) (by omega) 3 (by omega) (by omega))) ∧
      (qdim (p := 9) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = -1 ∧
       spinContent (Primary.z2Line (p := 9) (q := 5) (by omega) (by omega)) =
         {↑(1 / 4 : ℚ), ↑(-1 / 4 : ℚ)} ∧
       qdim (p := 6) (q := 5) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1 ∧
       spinContent (Primary.z2Line (p := 6) (q := 5) (by omega) (by omega)) =
         {0, ↑(1 / 2 : ℚ)}) := by
  refine ⟨effCentralCharge_strictMono_left (by omega) (by omega) (by omega),
    by norm_num [kacWeight_def], (halfInt_q5_comm (p := 9) (by omega) (by decide)).1,
    (halfInt_q5_comm (p := 9) (by omega) (by decide)).2,
    ⟨by rw [qdim_firstRow_three_M_p_5 (by omega) (by decide)]; norm_num,
     by rw [qdim_firstRow_three_M_p_5 (by omega) (by decide)]; norm_num,
     by linarith [Real.goldenRatio_pos, inv_pos.mpr Real.goldenRatio_pos],
     by rw [spinContent_M_p_5_L31 (by omega) (by decide),
          spinContent_M_p_5_L31 (by omega) (by decide)]; norm_num⟩,
    ⟨qdim_z2Line_eq_neg_one (by decide) (by omega) (by omega) ⟨4, rfl⟩ (by decide),
     spinContent_z2Line_anomalous (by decide) (by omega) (by omega) ⟨4, rfl⟩ (by decide),
     qdim_z2Line_eq_one (by decide) (by omega) (by omega) (Or.inl ⟨3, rfl⟩),
     spinContent_z2Line_nonanomalous (by decide) (by omega) (by omega) (Or.inl ⟨3, rfl⟩)⟩⟩

/-! ### Section 4.4: Flows to $\mathcal{M}(p, 2)$ or $\mathcal{M}(2, q)$ -/

/-- For $q = 2$, $\mathcal{M}(p, 2)$ has no nontrivial $\mathbb{Z}_2$ symmetry: $L_{(1, 1)}$
absorbs the $\mathbb{Z}_2$ line, every primary is uncharged, and its spin content is $\{0\}$. -/
theorem q_eq_two_no_z2 {p : ℕ} (hp : 2 ≤ p) (hp2 : Nat.Coprime p 2) :
    Primary.z2Line (p := p) (q := 2) hp le_rfl = Primary.vac hp le_rfl ∧
      (∀ u : Primary p 2, u.z2Charge hp2 = 0) ∧
      spinContent (Primary.z2Line (p := p) (q := 2) hp le_rfl) = {(0 : AddCircle (1 : ℚ))} := by
  refine ⟨Primary.z2Line_eq_vac_of_q_eq_two hp, Primary.z2Charge_eq_zero_of_q_eq_two hp2, ?_⟩
  rw [Primary.z2Line_eq_vac_of_q_eq_two hp, spinContent_vac hp2 hp le_rfl]

/-- In $\mathcal{M}(2k + 1, 2)$, the formal deforming index $s = 2k + 1$ lies outside the Kac
table bound $s < p$, and there are $k$ primary operators. -/
theorem M_2k_add_1_2_deform_outside_kac (k : ℕ) :
    ¬ (2 * k + 1 < 2 * k + 1) ∧ ¬ (∃ x : KacIdx (2 * k + 1) 2, x.s = 2 * k + 1) ∧
      Fintype.card (Primary (2 * k + 1) 2) = k := by
  refine ⟨Nat.lt_irrefl _, fun ⟨x, hx⟩ ↦ by have := x.hs_lt; omega, ?_⟩
  rw [card_primary (by rw [Nat.coprime_comm]; exact Nat.coprime_two_left.mpr (by simp))]; omega

private noncomputable def primary2kAdd1TwoEquivOf (k : ℕ) (g : Fin k → ℕ)
    (hg1 : ∀ i : Fin k, 1 ≤ g i) (hgp : ∀ i : Fin k, g i < 2 * k + 1)
    (hinj : ∀ i j : Fin k, g i = g j ∨ g i + g j = 2 * k + 1 → i = j) :
    Fin k ≃ Primary (2 * k + 1) 2 :=
  Equiv.ofBijective (fun i ↦ Primary.firstCol le_rfl (g i) (hg1 i) (hgp i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h ↦ by
      dsimp only at h
      rw [Primary.firstCol_def, Primary.firstCol_def, Primary.mk_eq_iff] at h
      have := hgp j
      rcases h with h | h <;>
        (have hs := congrArg KacIdx.s h; simp only [KacIdx.flip_s] at hs
         exact hinj i j (by omega)),
      by rw [Fintype.card_fin, (M_2k_add_1_2_deform_outside_kac k).2.2]⟩)

/-- Fundamental-domain parameterization `Fin k ≃ Primary (2 * k + 1) 2` via consecutive
first-column operators $\phi_{(1, l)}$ for $l = 1, \dots, k$ (Section 4.4, line 623). -/
noncomputable def primary2kAdd1TwoSeqEquiv (k : ℕ) : Fin k ≃ Primary (2 * k + 1) 2 :=
  primary2kAdd1TwoEquivOf k (fun i ↦ i.1 + 1) (fun _ ↦ by omega) (fun i ↦ by omega)
    fun i j _ ↦ Fin.ext (by omega)

theorem primary2kAdd1TwoSeqEquiv_def (k : ℕ) (i : Fin k) :
    primary2kAdd1TwoSeqEquiv k i =
      Primary.firstCol (p := 2 * k + 1) (q := 2) le_rfl (i.1 + 1) (by omega) (by omega) := by
  unfold primary2kAdd1TwoSeqEquiv primary2kAdd1TwoEquivOf; rfl

@[simp]
theorem primary2kAdd1TwoSeqEquiv_apply (k : ℕ) (i : Fin k) :
    primary2kAdd1TwoSeqEquiv k i =
      Primary.firstCol (p := 2 * k + 1) (q := 2) le_rfl (i.1 + 1) (by omega) (by omega) :=
  primary2kAdd1TwoSeqEquiv_def k i

/-- Odd-index parameterization `Fin k ≃ Primary (2 * k + 1) 2` via $\phi_{(1, 2m+1)}$ for
$l = 1, 3, \dots, 2k - 1$ (Section 4.4, footnote 8). -/
noncomputable def primary2kAdd1TwoOddEquiv (k : ℕ) : Fin k ≃ Primary (2 * k + 1) 2 :=
  primary2kAdd1TwoEquivOf k (fun m ↦ 2 * m.1 + 1) (fun _ ↦ by omega) (fun m ↦ by omega)
    fun i j _ ↦ Fin.ext (by omega)

theorem primary2kAdd1TwoOddEquiv_def (k : ℕ) (m : Fin k) :
    primary2kAdd1TwoOddEquiv k m =
      Primary.firstCol (p := 2 * k + 1) (q := 2) le_rfl (2 * m.1 + 1) (by omega) (by omega) := by
  unfold primary2kAdd1TwoOddEquiv primary2kAdd1TwoEquivOf; rfl

@[simp]
theorem primary2kAdd1TwoOddEquiv_apply (k : ℕ) (m : Fin k) :
    primary2kAdd1TwoOddEquiv k m =
      Primary.firstCol (p := 2 * k + 1) (q := 2) le_rfl (2 * m.1 + 1) (by omega) (by omega) :=
  primary2kAdd1TwoOddEquiv_def k m

/-- Footnote 8 (`minimalmodelRGflow.tex:623`): in $\mathcal{M}(2k + 1, 2)$ ($k \ge 1$), the
identified primary operators are parameterized equivalently by $\phi_{(1, l)}$ for
$l = 1, \dots, k$ and by $\phi_{(1, l)}$ for odd $l = 1, 3, \dots, 2k - 1$. -/
theorem M_2k_add_1_2_primary_reps (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Primary (2 * k + 1) 2) = k ∧
      Primary.z2Line (p := 2 * k + 1) (q := 2) (by omega) le_rfl =
        Primary.vac (p := 2 * k + 1) (q := 2) (by omega) le_rfl ∧
      (∀ u : Primary (2 * k + 1) 2, ∃ (i : Fin k),
        u = Primary.firstCol (p := 2 * k + 1) (q := 2) le_rfl (i.1 + 1) (by omega) (by omega)) ∧
      (∀ u : Primary (2 * k + 1) 2, ∃ (m : Fin k), u = Primary.firstCol (p := 2 * k + 1) (q := 2)
        le_rfl (2 * m.1 + 1) (by omega) (by omega)) :=
  ⟨(M_2k_add_1_2_deform_outside_kac k).2.2, Primary.z2Line_eq_vac_of_q_eq_two (by omega),
    fun u ↦ ⟨(primary2kAdd1TwoSeqEquiv k).symm u,
      by rw [← primary2kAdd1TwoSeqEquiv_apply, Equiv.apply_symm_apply]⟩,
    fun u ↦ ⟨(primary2kAdd1TwoOddEquiv k).symm u,
      by rw [← primary2kAdd1TwoOddEquiv_apply, Equiv.apply_symm_apply]⟩⟩

/-- When $q \ge 3$ is odd, $\mathcal{M}(2q - 2, q) \to \mathcal{M}(2, q)$ ($k = 1, I = q - 2$)
is induced by $\phi_{(1, 3)}$, decreases $c_{\mathrm{eff}}$, and maps a nontrivial non-anomalous
$\mathbb{Z}_2$ symmetry in the UV to a trivial $\mathbb{Z}_2$ in the IR. -/
theorem flow_to_M_2_q_z2_fate {q : ℕ} (hq : 3 ≤ q) (hq_odd : Odd q) :
    let hcop_ir : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
    (Even (2 * q - 2) ∧ 4 ≤ 2 * q - 2) ∧
      (Primary.z2Line (p := 2 * q - 2) (q := q) (by omega) (by omega) ≠
          Primary.vac (by omega) (by omega) ∧
        qdim (p := 2 * q - 2) (q := q) (by omega) (by omega)
          (Primary.z2Line (p := 2 * q - 2) (q := q) (by omega) (by omega)) = 1 ∧
        spinContent (Primary.z2Line (p := 2 * q - 2) (q := q) (by omega) (by omega)) =
          {0, ↑(1 / 2 : ℚ)}) ∧
      (Primary.z2Line (p := 2) (q := q) le_rfl (by omega) = Primary.vac le_rfl (by omega) ∧
        (∀ u : Primary 2 q, u.z2Charge hcop_ir = 0) ∧
        spinContent (Primary.z2Line (p := 2) (q := q) le_rfl (by omega)) =
          {(0 : AddCircle (1 : ℚ))}) ∧
      effCentralCharge 2 q < effCentralCharge (2 * q - 2) q ∧
      (0 < kacWeight (2 * q - 2) q 1 3 ∧ kacWeight (2 * q - 2) q 1 3 < 1) := by
  have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
  have hcop_uv : Nat.Coprime (2 * q - 2) q := by
    rw [show 2 * q - 2 = 1 * q + (q - 2) by omega, add_comm, Nat.coprime_add_mul_right_left]
    exact (Nat.coprime_self_sub_left (by omega : 2 ≤ q)).mpr h2q
  have hev : Even (2 * q - 2) := ⟨q - 1, by omega⟩
  have hkac : 0 < kacWeight (2 * q - 2) q 1 3 ∧ kacWeight (2 * q - 2) q 1 3 < 1 := by
    have h := (kacWeight_firstCol_odd_leastRelevant (k := 1) (q := q) (I := q - 2)
      le_rfl (by omega) (by omega)).1
    rwa [show 1 * q + (q - 2) = 2 * q - 2 by omega] at h
  refine ⟨⟨hev, by omega⟩,
    ⟨Primary.z2Line_ne_vac (by omega) hq,
     qdim_z2Line_eq_one hcop_uv (by omega) (by omega) (Or.inl hev),
     spinContent_z2Line_nonanomalous hcop_uv (by omega) hq (Or.inl hev)⟩,
    ⟨Primary.z2Line_eq_vac_of_p_eq_two (by omega), Primary.z2Charge_eq_zero_of_p_eq_two h2q,
     by rw [Primary.z2Line_eq_vac_of_p_eq_two (by omega), spinContent_vac h2q le_rfl (by omega)]⟩,
    effCentralCharge_strictMono_left (by omega) (by omega) (by omega), hkac⟩

/-- Classification of $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$ flows landing on
$\mathcal{M}(2, q)$ ($q \ge 3$): $kq - I = 2$ iff $k = 1$, $I = q - 2$, and $q$ is odd. -/
theorem flow_to_M_2_q_classification {k q I : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q) (hI1 : 1 ≤ I)
    (hIq : I < q) (hcop : Nat.Coprime (k * q - I) q) :
    (k * q - I = 2 ↔ k = 1 ∧ I = q - 2 ∧ Odd q) ∧
      (k = 1 → I = q - 2 → ∀ hq_odd : Odd q,
        (Even (k * q + I) ∧ 4 ≤ k * q + I) ∧
          (Primary.z2Line (p := k * q + I) (q := q) (by nlinarith) (by omega) ≠
              Primary.vac (by nlinarith) (by omega) ∧
            qdim (p := k * q + I) (q := q) (by nlinarith) (by omega)
              (Primary.z2Line (p := k * q + I) (q := q) (by nlinarith) (by omega)) = 1 ∧
            spinContent (Primary.z2Line (p := k * q + I) (q := q) (by nlinarith) (by omega)) =
              {0, ↑(1 / 2 : ℚ)}) ∧
          (Primary.z2Line (p := 2) (q := q) le_rfl (by omega) = Primary.vac le_rfl (by omega) ∧
            (∀ u : Primary 2 q, u.z2Charge (Nat.coprime_two_left.mpr hq_odd) = 0) ∧
            spinContent (Primary.z2Line (p := 2) (q := q) le_rfl (by omega)) =
              {(0 : AddCircle (1 : ℚ))}) ∧
          effCentralCharge 2 q < effCentralCharge (k * q + I) q ∧
          (0 < kacWeight (k * q + I) q 1 3 ∧ kacWeight (k * q + I) q 1 3 < 1)) := by
  refine ⟨⟨fun h2 ↦ ?_, by rintro ⟨rfl, rfl, _⟩; omega⟩, fun hk1 hI hq_odd ↦ ?_⟩
  · have hk1 : k = 1 := by
      by_contra hk_ne; have hmul : 2 * q ≤ k * q := Nat.mul_le_mul_right q (by omega); omega
    subst hk1; exact ⟨rfl, by omega, Nat.coprime_two_left.mp (h2 ▸ hcop)⟩
  · suffices h : ∀ p (hp2 : 2 ≤ p), p = 2 * q - 2 → (Even p ∧ 4 ≤ p) ∧
        (Primary.z2Line (p := p) (q := q) hp2 (by omega) ≠
            Primary.vac (p := p) (q := q) hp2 (by omega) ∧
          qdim (p := p) (q := q) hp2 (by omega)
            (Primary.z2Line (p := p) (q := q) hp2 (by omega)) = 1 ∧
          spinContent (Primary.z2Line (p := p) (q := q) hp2 (by omega)) = {0, ↑(1 / 2 : ℚ)}) ∧
        (Primary.z2Line (p := 2) (q := q) le_rfl (by omega) = Primary.vac le_rfl (by omega) ∧
          (∀ u : Primary 2 q, u.z2Charge (Nat.coprime_two_left.mpr hq_odd) = 0) ∧
          spinContent (Primary.z2Line (p := 2) (q := q) le_rfl (by omega)) =
            {(0 : AddCircle (1 : ℚ))}) ∧
        effCentralCharge 2 q < effCentralCharge p q ∧
        (0 < kacWeight p q 1 3 ∧ kacWeight p q 1 3 < 1) by
      exact h (k * q + I) (by nlinarith) (by rw [hk1, hI]; omega)
    rintro p hp2 rfl; exact flow_to_M_2_q_z2_fate hq hq_odd

/-- Explicit massive flow $\mathcal{M}(4, 3) \to \mathcal{M}(2, 3)$ ($k = 1, I = 1, q = 3$)
induced by $\phi_{(1, 3)}$ ($h_{1, 3} = 1/2 < 1$), where the critical Ising $\mathbb{Z}_2$
symmetry disappears in $\mathcal{M}(2, 3)$. -/
theorem M_4_3_to_M_2_3_example :
    effCentralCharge 4 3 = 1 / 2 ∧ effCentralCharge 2 3 = 0 ∧
      effCentralCharge 2 3 < effCentralCharge 4 3 ∧ kacWeight 4 3 1 3 = 1 / 2 ∧
      Fintype.card (Primary 4 3) = 3 ∧ Fintype.card (Primary 2 3) = 1 ∧
      (Primary.z2Line (p := 4) (q := 3) (by omega) (by omega) ≠ Primary.vac (by omega) (by omega) ∧
        qdim (p := 4) (q := 3) (by omega) (by omega) (Primary.z2Line (by omega) (by omega)) = 1 ∧
        spinContent (Primary.z2Line (p := 4) (q := 3) (by omega) (by omega)) = {0, ↑(1 / 2 : ℚ)} ∧
        (Primary.firstCol (p := 4) (q := 3) (by omega) 2 (by omega) (by omega)).z2Charge
          (by decide) = 1) ∧
      (Primary.z2Line (p := 2) (q := 3) le_rfl (by omega) = Primary.vac le_rfl (by omega) ∧
        (∀ u : Primary 2 3, u.z2Charge (by decide) = 0) ∧
        spinContent (Primary.z2Line (p := 2) (q := 3) le_rfl (by omega)) =
          {(0 : AddCircle (1 : ℚ))}) := by
  have h3 := flow_to_M_2_q_z2_fate (q := 3) (by omega) ⟨1, rfl⟩
  refine ⟨by norm_num [effCentralCharge_def], by norm_num [effCentralCharge_def], h3.2.2.2.1,
    by norm_num [kacWeight_def], by rw [card_primary (by decide)],
    by rw [card_primary (by decide)], ⟨h3.2.1.1, h3.2.1.2.1, h3.2.1.2.2, ?_⟩, h3.2.2.1⟩
  rw [Primary.firstCol_def, Primary.z2Charge_mk, kacZ2Charge_def]; decide

end Papers.arxiv_2407_21353
