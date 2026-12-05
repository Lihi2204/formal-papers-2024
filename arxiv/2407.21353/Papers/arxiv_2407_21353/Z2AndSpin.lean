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

public import Papers.arxiv_2407_21353.Verlinde
public import TauCeti.Algebra.AddCircle
import Mathlib.Tactic

/-!
# Invertible $\mathbb{Z}_2$ Symmetry, RG Invariants, and Spin Contents

Formalizes the invertible $\mathbb{Z}_2$ topological defect line $L_{(q-1, 1)}$, its $\mathbb{Z}_2$
charges, fusion rule compatibility, quantum dimension and anomaly sign, the $S$-modular
transformation of the defect torus partition function, and the defect Hilbert space spin content
$\{h_c - h_d\}$ mod $\mathbb{Z}$ and $\frac{1}{2}\mathbb{Z}$ via `TauCeti.Algebra.AddCircle`.

## Main declarations

- `Papers.arxiv_2407_21353.Primary.z2Line`, `Papers.arxiv_2407_21353.fusionCoeff_z2Line_self`.
- `Papers.arxiv_2407_21353.Primary.z2Charge`, `Papers.arxiv_2407_21353.z2Charge_add_of_fusion`,
  `Papers.arxiv_2407_21353.verlindeAction_z2Line`.
- `Papers.arxiv_2407_21353.qdim_z2Line_eq_neg_one`,
  `Papers.arxiv_2407_21353.qdim_z2Line_eq_one`.
- `Papers.arxiv_2407_21353.defect_partition_s_transform`.
- `Papers.arxiv_2407_21353.spinContent`, `Papers.arxiv_2407_21353.spinContentHalf`,
  `Papers.arxiv_2407_21353.spinContent_z2Line_anomalous`,
  `Papers.arxiv_2407_21353.spinContent_z2Line_nonanomalous`.

## Source correspondence

- `minimalmodelRGflow.tex`
  (`arXiv:2407.21353v1`, §2.2 & §2.3):
  - Eq. (11) / §2.2: `Primary.z2Line`, `Primary.z2Charge`, `z2Charge_add_of_fusion`,
    `qdim_z2Line_eq_neg_one`, `qdim_z2Line_eq_one`.
  - Eq. (15)–(19) / §2.3 (`minimalmodelRGflow.tex:256-267`): `qdim_z2Line_sq`,
    `defect_partition_s_transform`, `spinContent`, `spinContent_z2Line_anomalous`,
    `spinContent_z2Line_nonanomalous`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_21353

/-! ### Invertible $\mathbb{Z}_2$ Defect Line $L_{(q-1, 1)}$ and $\mathbb{Z}_2$ Charge -/

/-- The invertible $\mathbb{Z}_2$ topological defect line $L_{(q-1, 1)}$ in $\mathcal{M}(p, q)$. -/
def Primary.z2Line {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : Primary p q :=
  Primary.firstRow hp (q - 1) (by omega) (by omega)

theorem Primary.z2Line_def {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Primary.z2Line hp hq = Primary.firstRow hp (q - 1) (by omega) (by omega) := by
  unfold Primary.z2Line; rfl

theorem Primary.z2Line_eq_vac_of_q_eq_two {p : ℕ} (hp : 2 ≤ p) :
    Primary.z2Line (q := 2) hp le_rfl = Primary.vac hp le_rfl := by
  rw [Primary.z2Line_def, Primary.firstRow_def, Primary.vac_eq_mk]
  congr 1

theorem Primary.z2Line_eq_vac_of_p_eq_two {q : ℕ} (hq : 2 ≤ q) :
    Primary.z2Line (p := 2) le_rfl hq = Primary.vac le_rfl hq := by
  rw [Primary.z2Line_def, Primary.firstRow_def, Primary.vac_eq_mk, Primary.mk_eq_iff]
  right
  ext <;> simp [KacIdx.flip_r, KacIdx.flip_s, KacIdx.vac_r, KacIdx.vac_s]

theorem Primary.z2Line_ne_vac {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Primary.z2Line (p := p) (q := q) (by omega) (by omega) ≠
      Primary.vac (by omega) (by omega) := by
  rw [Primary.z2Line_def, Primary.firstRow_def, Primary.vac_eq_mk]
  intro h
  rw [Primary.mk_eq_iff] at h
  rcases h with h | h
  · have hr := congrArg KacIdx.r h
    dsimp at hr
    omega
  · have hs := congrArg KacIdx.s h
    simp only [KacIdx.flip_s, KacIdx.vac_s] at hs
    omega

theorem fusionCoeff_z2Line_mk {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : KacIdx p q) (c : Primary p q) :
    fusionCoeff (Primary.z2Line hp hq) (Primary.mk x) c =
      if c = Primary.mk ⟨q - x.r, x.s, by have := x.hr_lt; omega,
        by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩ then 1 else 0 := by
  induction c using Primary.ind with | h y =>
  let x' : KacIdx p q := ⟨q - x.r, x.s, by have := x.hr_lt; omega,
    by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩
  rw [Primary.z2Line_def, Primary.firstRow_def, fusionCoeff_mk, rawFusion_def, rawFusion_def]
  simp only [KacIdx.flip_r, KacIdx.flip_s]
  rw [su2Channel_q_sub_one hq x.r y.r x.hr_pos x.hr_lt y.hr_pos y.hr_lt,
    su2Channel_one_left x.s y.s x.hs_pos x.hs_lt,
    su2Channel_q_sub_one hq x.r (q - y.r) x.hr_pos x.hr_lt y.flip.hr_pos y.flip.hr_lt,
    su2Channel_one_left x.s (p - y.s) x.hs_pos x.hs_lt]
  have hyr := y.hr_lt.le
  have hys := y.hs_lt.le
  have hxr := x.hr_lt.le
  have hxs := x.hs_lt.le
  have hmk_iff : Primary.mk y = Primary.mk x' ↔
      (y.r = q - x.r ∧ x.s = y.s) ∨ (y.r = x.r ∧ x.s = p - y.s) := by
    rw [Primary.mk_eq_iff]
    constructor
    · rintro (h | h)
      · left; exact ⟨congrArg KacIdx.r h, (congrArg KacIdx.s h).symm⟩
      · right
        have hr := congrArg KacIdx.r h
        have hs := congrArg KacIdx.s h
        simp only [x', KacIdx.flip_r, KacIdx.flip_s] at hr hs
        exact ⟨by omega, by omega⟩
    · rintro (⟨hr, hs⟩ | ⟨hr, hs⟩)
      · left; ext <;> [exact hr; exact hs.symm]
      · right; ext <;> simp only [x', KacIdx.flip_r, KacIdx.flip_s] <;> omega
  have h12 : ¬ ((y.r = q - x.r ∧ x.s = y.s) ∧ (q - y.r = q - x.r ∧ x.s = p - y.s)) := by
    rintro ⟨⟨h1r, h1s⟩, ⟨h2r, h2s⟩⟩
    have hq2 : 2 ∣ q := by omega
    have hp2 : 2 ∣ p := by omega
    exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
  by_cases h1 : y.r = q - x.r ∧ x.s = y.s
  · have h2 : ¬ (q - y.r = q - x.r ∧ x.s = p - y.s) := fun h2 ↦ h12 ⟨h1, h2⟩
    have hmk : Primary.mk y = Primary.mk x' := hmk_iff.mpr (Or.inl h1)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmk hn)]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1.1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h1.2 hn), mul_one]
    by_cases h2r : q - y.r = q - x.r
    · have h2s : x.s ≠ p - y.s := fun hs ↦ h2 ⟨h2r, hs⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2s), mul_zero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2r), zero_mul, add_zero]
  · by_cases h2 : q - y.r = q - x.r ∧ x.s = p - y.s
    · have hmk : Primary.mk y = Primary.mk x' := hmk_iff.mpr (Or.inr ⟨by omega, h2.2⟩)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmk hn)]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2.1 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h2.2 hn), mul_one]
      by_cases h1r : y.r = q - x.r
      · have h1s : x.s ≠ y.s := fun hs ↦ h1 ⟨h1r, hs⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1s), mul_zero, zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1r), zero_mul, zero_add]
    · have hmk : Primary.mk y ≠ Primary.mk x' := by
        intro h
        rcases hmk_iff.mp h with h' | h'
        · exact h1 h'
        · exact h2 ⟨by omega, h'.2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk)]
      have hz1 : (if y.r = q - x.r then 1 else 0) * (if x.s = y.s then 1 else 0) = 0 := by
        by_cases h1r : y.r = q - x.r
        · have h1s : x.s ≠ y.s := fun hs ↦ h1 ⟨h1r, hs⟩
          simp [h1s]
        · simp [h1r]
      have hz2 : (if q - y.r = q - x.r then 1 else 0) * (if x.s = p - y.s then 1 else 0) = 0 := by
        by_cases h2r : q - y.r = q - x.r
        · have h2s : x.s ≠ p - y.s := fun hs ↦ h2 ⟨h2r, hs⟩
          simp [h2s]
        · simp [h2r]
      rw [hz1, hz2, add_zero]

theorem fusionCoeff_z2Line_self {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (c : Primary p q) :
    fusionCoeff (Primary.z2Line hp hq) (Primary.z2Line hp hq) c =
      if c = Primary.vac hp hq then 1 else 0 := by
  let z0 : KacIdx p q := ⟨q - 1, 1, by omega, by omega, le_rfl, by omega⟩
  have hz : Primary.z2Line hp hq = Primary.mk z0 := by
    rw [Primary.z2Line_def, Primary.firstRow_def]
  have h := fusionCoeff_z2Line_mk hpq hp hq z0 c
  rw [← hz] at h
  have hv : Primary.mk ⟨q - z0.r, z0.s, by have := z0.hr_lt; omega,
      by have := z0.hr_pos; have := z0.hr_lt; omega, z0.hs_pos, z0.hs_lt⟩ =
      Primary.vac hp hq := by
    rw [Primary.vac_eq_mk]
    congr 1
    ext <;> simp [z0]; omega
  rw [h, hv]

theorem fusionCoeff_z2Line_ne_zero_iff {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (c d : Primary p q) :
    fusionCoeff c d (Primary.z2Line hp hq) ≠ 0 ↔
      ∃ x : KacIdx p q, c = Primary.mk x ∧
        d = Primary.mk ⟨q - x.r, x.s, by have := x.hr_lt; omega,
          by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩ := by
  induction c using Primary.ind with | h x =>
  rw [← fusionCoeff_symm_out, fusionCoeff_comm, fusionCoeff_z2Line_mk hpq hp hq]
  constructor
  · intro hne
    by_cases heq : d = Primary.mk ⟨q - x.r, x.s, by have := x.hr_lt; omega,
        by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩
    · exact ⟨x, rfl, heq⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at hne
      exact absurd rfl hne
  · rintro ⟨y, hy, rfl⟩
    have hyx : x = y ∨ x = y.flip := (Primary.mk_eq_iff x y).mp hy
    let dx : KacIdx p q := ⟨q - x.r, x.s, by have := x.hr_lt; omega,
      by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩
    let dy : KacIdx p q := ⟨q - y.r, y.s, by have := y.hr_lt; omega,
      by have := y.hr_pos; have := y.hr_lt; omega, y.hs_pos, y.hs_lt⟩
    have hdx_dy : Primary.mk dy = Primary.mk dx := by
      rw [Primary.mk_eq_iff]
      rcases hyx with rfl | h
      · left; rfl
      · right
        have hr := congrArg KacIdx.r h
        have hs := congrArg KacIdx.s h
        simp only [KacIdx.flip_r, KacIdx.flip_s] at hr hs
        ext <;> simp only [dx, dy, KacIdx.flip_r, KacIdx.flip_s]
        · have := y.hr_lt.le; omega
        · have := y.hs_lt.le; omega
    rw [hdx_dy, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    exact one_ne_zero

/-- The $\mathbb{Z}_2$ charge on Kac indices `(r, s)` in Eq. (11) (Section 2.2):
`r - 1 mod 2` when `q` is even, `s - 1 mod 2` when `p` is even, and `r + s - 2 mod 2` when both
`p` and `q` are odd. -/
def kacZ2Charge (p q : ℕ) (x : KacIdx p q) : ZMod 2 :=
  if Even q then ((x.r - 1 : ℕ) : ZMod 2)
  else if Even p then ((x.s - 1 : ℕ) : ZMod 2)
  else ((x.r + x.s - 2 : ℕ) : ZMod 2)

theorem kacZ2Charge_def (p q : ℕ) (x : KacIdx p q) :
    kacZ2Charge p q x =
      if Even q then ((x.r - 1 : ℕ) : ZMod 2)
      else if Even p then ((x.s - 1 : ℕ) : ZMod 2)
      else ((x.r + x.s - 2 : ℕ) : ZMod 2) := by
  unfold kacZ2Charge; rfl

theorem kacZ2Charge_flip {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    kacZ2Charge p q x.flip = kacZ2Charge p q x := by
  simp only [kacZ2Charge_def, KacIdx.flip_r, KacIdx.flip_s]
  have hx := x.hr_pos
  have hx2 := x.hr_lt
  have hy := x.hs_pos
  have hy2 := x.hs_lt
  by_cases hq : Even q
  · simp only [hq, ↓reduceIte]
    rcases hq with ⟨k, rfl⟩
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega
  · by_cases hp : Even p
    · simp only [hq, hp, ↓reduceIte]
      rcases hp with ⟨k, rfl⟩
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      omega
    · simp only [hq, hp, ↓reduceIte]
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      have hqo : q % 2 = 1 :=
        Nat.not_even_iff_odd.mp hq |> fun h ↦ by obtain ⟨k, rfl⟩ := h; omega
      have hpo : p % 2 = 1 :=
        Nat.not_even_iff_odd.mp hp |> fun h ↦ by obtain ⟨k, rfl⟩ := h; omega
      omega

/-- The $\mathbb{Z}_2$ charge descended to identified primaries `Primary p q`. -/
def Primary.z2Charge {p q : ℕ} (hpq : Nat.Coprime p q) : Primary p q → ZMod 2 :=
  Quotient.lift (kacZ2Charge p q) (by
    intro a b hab
    rcases hab with rfl | rfl
    · rfl
    · exact kacZ2Charge_flip hpq b)

@[simp]
theorem Primary.z2Charge_mk {p q : ℕ} (hpq : Nat.Coprime p q) (x : KacIdx p q) :
    (Primary.mk x).z2Charge hpq = kacZ2Charge p q x := by
  unfold Primary.z2Charge
  rw [Primary.mk_def, Quotient.lift_mk]

@[simp]
theorem Primary.z2Charge_vac {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (Primary.vac hp hq).z2Charge hpq = 0 := by
  rw [Primary.vac_eq_mk, Primary.z2Charge_mk, kacZ2Charge_def, KacIdx.vac_r, KacIdx.vac_s]
  split_ifs <;> simp

theorem Primary.z2Charge_eq_zero_of_p_eq_two {q : ℕ} (hq_cop : Nat.Coprime 2 q)
    (u : Primary 2 q) : u.z2Charge hq_cop = 0 := by
  induction u using Primary.ind with | h x =>
  rw [Primary.z2Charge_mk, kacZ2Charge_def]
  have hq : ¬ Even q := fun hq ↦
    Nat.not_coprime_of_dvd_of_dvd (by decide) (by decide) (even_iff_two_dvd.mp hq) hq_cop
  have hp : Even 2 := by decide
  simp only [hq, hp, ↓reduceIte]
  have hs1 : x.s = 1 := by have := x.hs_pos; have := x.hs_lt; omega
  simp [hs1]

theorem Primary.z2Charge_eq_zero_of_q_eq_two {p : ℕ} (hp_cop : Nat.Coprime p 2)
    (u : Primary p 2) : u.z2Charge hp_cop = 0 := by
  induction u using Primary.ind with | h x =>
  rw [Primary.z2Charge_mk, kacZ2Charge_def]
  have hq : Even 2 := by decide
  simp only [hq, ↓reduceIte]
  have hr1 : x.r = 1 := by have := x.hr_pos; have := x.hr_lt; omega
  simp [hr1]

/-- The $\mathbb{Z}_2$ charge is additive under primary fusion `N_{ab}^c ≠ 0`. -/
theorem z2Charge_add_of_fusion {p q : ℕ} (hpq : Nat.Coprime p q) (a b c : Primary p q)
    (h : fusionCoeff a b c ≠ 0) :
    c.z2Charge hpq = a.z2Charge hpq + b.z2Charge hpq := by
  induction a using Primary.ind with | h x =>
  induction b using Primary.ind with | h y =>
  induction c using Primary.ind with | h z =>
  rw [fusionCoeff_mk] at h
  have hpos : rawFusion p q x y z = 1 ∨ rawFusion p q x y z.flip = 1 := by
    have h1 := rawFusion_le_one p q x y z
    have h2 := rawFusion_le_one p q x y z.flip
    omega
  suffices key : ∀ w : KacIdx p q, rawFusion p q x y w = 1 →
      kacZ2Charge p q w = kacZ2Charge p q x + kacZ2Charge p q y by
    rcases hpos with hw | hw
    · simpa [Primary.z2Charge_mk] using key z hw
    · have hk := key z.flip hw
      rw [kacZ2Charge_flip hpq] at hk
      simpa [Primary.z2Charge_mk] using hk
  intro w hw
  rw [rawFusion_def] at hw
  have hwr : su2Channel q x.r y.r w.r = 1 := by
    have := su2Channel_le_one q x.r y.r w.r
    have := su2Channel_le_one p x.s y.s w.s
    nlinarith
  have hws : su2Channel p x.s y.s w.s = 1 := by
    have := su2Channel_le_one q x.r y.r w.r
    have := su2Channel_le_one p x.s y.s w.s
    nlinarith
  rw [su2Channel_eq_one_iff] at hwr hws
  have hxr := x.hr_pos; have hyr := y.hr_pos; have hwr1 := w.hr_pos
  have hxs := x.hs_pos; have hys := y.hs_pos; have hws1 := w.hs_pos
  simp only [kacZ2Charge_def]
  by_cases hq : Even q
  · simp only [hq, ↓reduceIte, ← Nat.cast_add]
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega
  · by_cases hp : Even p
    · simp only [hq, hp, ↓reduceIte, ← Nat.cast_add]
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      omega
    · simp only [hq, hp, ↓reduceIte, ← Nat.cast_add]
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      omega

theorem verlindeAction_z2Line_mk {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (u : KacIdx p q) :
    verlindeAction hp hq (Primary.z2Line hp hq) (Primary.mk u) =
      (-1 : ℝ) ^ (p * u.r + q * u.s + 1) := by
  rw [verlindeAction_def, Primary.z2Line_def, Primary.firstRow_def, Primary.vac_eq_mk,
    Primary.sMatrix_mk, Primary.sMatrix_mk, modularS_def, modularS_def]
  simp only [KacIdx.vac_r, KacIdx.vac_s]
  have hsqrt : (2 : ℝ) * Real.sqrt (2 / ((p : ℝ) * q)) ≠ 0 := by
    have hpR : (0 : ℝ) < p := by positivity
    have hqR : (0 : ℝ) < q := by positivity
    positivity
  simp only [Nat.cast_one, mul_one]
  have hsin_p : Real.sin (Real.pi * (q : ℝ) / p * u.s) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hpq.symm u.hs_pos u.hs_lt
  have hsin_q : Real.sin (Real.pi * (p : ℝ) / q * u.r) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hpq u.hr_pos u.hr_lt
  have hq_le : 1 ≤ q := by omega
  have harg :
      Real.pi * (p : ℝ) / q * ((q - 1 : ℕ) : ℝ) * u.r =
        ((p * u.r : ℕ) : ℝ) * Real.pi - (Real.pi * (p : ℝ) / q * u.r) := by
    rw [Nat.cast_sub hq_le]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hq0]
  rw [harg, sin_nat_mul_pi_sub]
  set S1 := Real.sin (Real.pi * (p : ℝ) / q * u.r)
  set S2 := Real.sin (Real.pi * (q : ℝ) / p * u.s)
  have hpow :
      (-1 : ℝ) ^ (1 + 1 * u.r + (q - 1) * u.s) * (-((-1 : ℝ) ^ (p * u.r))) =
        (-1 : ℝ) ^ (p * u.r + q * u.s + 1) * (-1 : ℝ) ^ (1 + 1 * u.r + 1 * u.s) := by
    have hm : -((-1 : ℝ) ^ (p * u.r)) = (-1 : ℝ) ^ (p * u.r + 1) := by
      rw [pow_add]; ring
    rw [hm, ← pow_add, ← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    have hq1 : (q - 1) * u.s + u.s = q * u.s := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_le]
    omega
  field_simp [hsqrt, hsin_p, hsin_q]
  have hre :
      -((-1 : ℝ) ^ (1 + 1 * u.r + (q - 1) * u.s) * (-1 : ℝ) ^ (p * u.r)) =
        (-1 : ℝ) ^ (1 + 1 * u.r + (q - 1) * u.s) * (-((-1 : ℝ) ^ (p * u.r))) := by ring
  rw [hre, hpow]
  ring

/-- When both `p` and `q` are odd, the $\mathbb{Z}_2$ line $L_{(q-1, 1)}$ has quantum dimension
`-1`, signaling its 't Hooft anomaly. -/
theorem qdim_z2Line_eq_neg_one {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hp_odd : Odd p) (hq_odd : Odd q) :
    qdim hp hq (Primary.z2Line hp hq) = -1 := by
  rw [qdim_eq_div, ← verlindeAction_def, Primary.vac_eq_mk, verlindeAction_z2Line_mk hpq hp hq]
  simp only [KacIdx.vac_r, KacIdx.vac_s, mul_one]
  rcases hp_odd with ⟨a, rfl⟩
  rcases hq_odd with ⟨b, rfl⟩
  have hmod : (2 * a + 1 + (2 * b + 1) + 1) % 2 = 1 := by omega
  have hpow : (-1 : ℝ) ^ (2 * a + 1 + (2 * b + 1) + 1) = (-1 : ℝ) ^ 1 :=
    neg_one_pow_eq_of_mod_two_eq hmod
  rw [hpow, pow_one]

/-- When `p` or `q` is even, the $\mathbb{Z}_2$ line $L_{(q-1, 1)}$ is non-anomalous and has
quantum dimension `1`. -/
theorem qdim_z2Line_eq_one {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (heven : Even p ∨ Even q) :
    qdim hp hq (Primary.z2Line hp hq) = 1 := by
  rw [qdim_eq_div, ← verlindeAction_def, Primary.vac_eq_mk, verlindeAction_z2Line_mk hpq hp hq]
  simp only [KacIdx.vac_r, KacIdx.vac_s, mul_one]
  have hev : (p + q + 1) % 2 = 0 := by
    rcases heven with hp_ev | hq_ev
    · have hqo : Odd q := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        exact Nat.not_coprime_of_dvd_of_dvd (by decide)
          (even_iff_two_dvd.mp hp_ev) (even_iff_two_dvd.mp h) hpq
      rcases hp_ev with ⟨a, rfl⟩
      rcases hqo with ⟨b, rfl⟩
      omega
    · have hpo : Odd p := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        exact Nat.not_coprime_of_dvd_of_dvd (by decide)
          (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp hq_ev) hpq
      rcases hpo with ⟨a, rfl⟩
      rcases hq_ev with ⟨b, rfl⟩
      omega
  have hpow : (-1 : ℝ) ^ (p + q + 1) = (-1 : ℝ) ^ 0 := neg_one_pow_eq_of_mod_two_eq hev
  rw [hpow, pow_zero]

/-- Squared quantum dimension `(d_{(q-1, 1)})^2 = 1` from $\mathbb{Z}_2$ fusion. -/
theorem qdim_z2Line_sq {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    qdim hp hq (Primary.z2Line hp hq) ^ 2 = 1 := by
  have hmul := qdim_mul hpq hp hq (Primary.z2Line hp hq) (Primary.z2Line hp hq)
  simp_rw [fusionCoeff_z2Line_self hpq hp hq] at hmul
  simp only [ite_mul, one_mul, zero_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
  rw [qdim_vac hpq hp hq] at hmul
  linarith [sq (qdim hp hq (Primary.z2Line hp hq))]

/-- Verlinde action of $L_{(q-1, 1)}$ on any primary `u` equals `d_{(q-1,1)} * (-1)^{q_2(u)}`. -/
theorem verlindeAction_z2Line {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (u : Primary p q) :
    verlindeAction hp hq (Primary.z2Line hp hq) u =
      qdim hp hq (Primary.z2Line hp hq) * (-1 : ℝ) ^ (u.z2Charge hpq).val := by
  induction u using Primary.ind with | h x =>
  rw [verlindeAction_z2Line_mk hpq hp hq, Primary.z2Charge_mk, kacZ2Charge_def]
  have hxr := x.hr_pos
  have hxs := x.hs_pos
  rcases Nat.even_or_odd q with hq_ev | hq_odd
  · have hp_odd : Odd p := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      exact Nat.not_coprime_of_dvd_of_dvd (by decide)
        (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp hq_ev) hpq
    rw [qdim_z2Line_eq_one hpq hp hq (Or.inr hq_ev), one_mul]
    simp only [hq_ev, ↓reduceIte]
    apply neg_one_pow_eq_of_mod_two_eq
    rw [ZMod.val_natCast 2 (x.r - 1), Nat.mod_mod, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    have hpz : (p : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff p 1 2).mpr (by
      rcases hp_odd with ⟨a, rfl⟩; change (2 * a + 1) % 2 = 1 % 2; omega)
    have hqz : (q : ZMod 2) = 0 := (ZMod.natCast_eq_natCast_iff q 0 2).mpr (by
      rcases hq_ev with ⟨b, rfl⟩; change (b + b) % 2 = 0 % 2; omega)
    push_cast
    rw [hpz, hqz, Nat.cast_sub hxr, sub_eq_add_neg, Nat.cast_one,
      show -(1 : ZMod 2) = 1 from rfl]
    ring
  · rcases Nat.even_or_odd p with hp_ev | hp_odd
    · rw [qdim_z2Line_eq_one hpq hp hq (Or.inl hp_ev), one_mul]
      have hne : ¬ Even q := Nat.not_even_iff_odd.mpr hq_odd
      simp only [hne, hp_ev, ↓reduceIte]
      apply neg_one_pow_eq_of_mod_two_eq
      rw [ZMod.val_natCast 2 (x.s - 1), Nat.mod_mod, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
      have hpz : (p : ZMod 2) = 0 := (ZMod.natCast_eq_natCast_iff p 0 2).mpr (by
        rcases hp_ev with ⟨a, rfl⟩; change (a + a) % 2 = 0 % 2; omega)
      have hqz : (q : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff q 1 2).mpr (by
        rcases hq_odd with ⟨b, rfl⟩; change (2 * b + 1) % 2 = 1 % 2; omega)
      push_cast
      rw [hpz, hqz, Nat.cast_sub hxs, sub_eq_add_neg, Nat.cast_one,
        show -(1 : ZMod 2) = 1 from rfl]
      ring
    · rw [qdim_z2Line_eq_neg_one hpq hp hq hp_odd hq_odd]
      have hne_q : ¬ Even q := Nat.not_even_iff_odd.mpr hq_odd
      have hne_p : ¬ Even p := Nat.not_even_iff_odd.mpr hp_odd
      simp only [hne_q, hne_p, ↓reduceIte]
      have hm : -1 * (-1 : ℝ) ^ (((x.r + x.s - 2 : ℕ) : ZMod 2)).val =
          (-1 : ℝ) ^ ((((x.r + x.s - 2 : ℕ) : ZMod 2)).val + 1) := by
        rw [pow_add]; ring
      rw [hm]
      apply neg_one_pow_eq_of_mod_two_eq
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
      have hpz : (p : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff p 1 2).mpr (by
        rcases hp_odd with ⟨a, rfl⟩; change (2 * a + 1) % 2 = 1 % 2; omega)
      have hqz : (q : ZMod 2) = 1 := (ZMod.natCast_eq_natCast_iff q 1 2).mpr (by
        rcases hq_odd with ⟨b, rfl⟩; change (2 * b + 1) % 2 = 1 % 2; omega)
      push_cast
      rw [ZMod.natCast_zmod_val, hpz, hqz, Nat.cast_sub (by omega : 2 ≤ x.r + x.s),
        show ((2 : ℕ) : ZMod 2) = 0 from rfl]
      push_cast
      ring

/-! ### Defect Torus Partition Function $S$-Transformation (Eq. (15)–(19)) -/

/-- Matrix identity underlying Eq. (15)–(19) of Section 2.3:
$\sum_b (S_{ab} / S_{0b}) S_{bc} S_{bd} = N_{cd}^a$. -/
theorem defect_torus_s_coeff {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a c d : Primary p q) :
    ∑ b : Primary p q, verlindeAction hp hq a b * b.sMatrix c * b.sMatrix d =
      (fusionCoeff c d a : ℝ) := by
  have h1 :
      ∑ b : Primary p q, verlindeAction hp hq a b * b.sMatrix c * b.sMatrix d =
        ∑ b : Primary p q, c.sMatrix b * d.sMatrix b * a.sMatrix b /
          (Primary.vac hp hq).sMatrix b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [verlindeAction_def, Primary.sMatrix_symm b c, Primary.sMatrix_symm b d]
    ring
  rw [h1, verlinde_formula hpq hp hq c d a]

/-- Modular $S$-transformation of the defect torus partition function with spatial insertion
$L_a$ (Eq. (15)–(19)): expanding $\chi_b(\tau) = \sum_c S_{bc} \chi_c(\tilde\tau)$ yields
$\sum_b (S_{ab}/S_{0b}) \chi_b \bar\chi_b = \sum_{c,d} N_{cd}^a \chi_c \bar\chi_d$. -/
theorem defect_partition_s_transform {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (a : Primary p q) (χtilde χbar_tilde : Primary p q → ℝ) :
    ∑ b : Primary p q, verlindeAction hp hq a b *
        (∑ c : Primary p q, b.sMatrix c * χtilde c) *
        (∑ d : Primary p q, b.sMatrix d * χbar_tilde d) =
      ∑ c : Primary p q, ∑ d : Primary p q,
        (fusionCoeff c d a : ℝ) * χtilde c * χbar_tilde d := by
  calc
    ∑ b : Primary p q, verlindeAction hp hq a b *
        (∑ c : Primary p q, b.sMatrix c * χtilde c) *
        (∑ d : Primary p q, b.sMatrix d * χbar_tilde d)
      = ∑ b : Primary p q, ∑ c : Primary p q, ∑ d : Primary p q,
          (verlindeAction hp hq a b * b.sMatrix c * b.sMatrix d) * χtilde c * χbar_tilde d := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
    _ = ∑ c : Primary p q, ∑ d : Primary p q,
          (∑ b : Primary p q, verlindeAction hp hq a b * b.sMatrix c * b.sMatrix d) *
            χtilde c * χbar_tilde d := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp_rw [Finset.sum_mul]
    _ = ∑ c : Primary p q, ∑ d : Primary p q,
          (fusionCoeff c d a : ℝ) * χtilde c * χbar_tilde d := by
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [defect_torus_s_coeff hpq hp hq a c d]

/-! ### Spin Content of Defect Hilbert Space $\mathcal{H}_{L_a}$ -/

/-- Spin content $\{h_c - h_d \pmod{\mathbb{Z}} \mid N_{cd}^a \neq 0\}$ of the defect Hilbert
space $\mathcal{H}_{L_a}$ (Section 2.3), valued in `AddCircle (1 : ℚ)`. -/
def spinContent {p q : ℕ} (a : Primary p q) : Set (AddCircle (1 : ℚ)) :=
  { s | ∃ c d : Primary p q,
    fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 : ℚ)) }

theorem spinContent_def {p q : ℕ} (a : Primary p q) :
    spinContent a = { s | ∃ c d : Primary p q,
      fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 : ℚ)) } := by
  unfold spinContent; rfl

theorem mem_spinContent_iff {p q : ℕ} (a : Primary p q) (s : AddCircle (1 : ℚ)) :
    s ∈ spinContent a ↔ ∃ c d : Primary p q,
      fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 : ℚ)) := by
  rw [spinContent_def]; rfl

theorem neg_mem_spinContent {p q : ℕ} {a : Primary p q} {s : AddCircle (1 : ℚ)}
    (hs : s ∈ spinContent a) : -s ∈ spinContent a := by
  rw [mem_spinContent_iff] at hs ⊢
  rcases hs with ⟨c, d, hne, rfl⟩
  refine ⟨d, c, ?_, ?_⟩
  · rwa [fusionCoeff_comm]
  · rw [← AddCircle.coe_neg, neg_sub]

/-- Spin content modulo $\frac{1}{2}\mathbb{Z}$ (used in Section 3.1), valued in
`AddCircle (1 / 2 : ℚ)`. -/
def spinContentHalf {p q : ℕ} (a : Primary p q) : Set (AddCircle (1 / 2 : ℚ)) :=
  { s | ∃ c d : Primary p q,
    fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 / 2 : ℚ)) }

theorem spinContentHalf_def {p q : ℕ} (a : Primary p q) :
    spinContentHalf a = { s | ∃ c d : Primary p q,
      fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 / 2 : ℚ)) } := by
  unfold spinContentHalf; rfl

theorem mem_spinContentHalf_iff {p q : ℕ} (a : Primary p q) (s : AddCircle (1 / 2 : ℚ)) :
    s ∈ spinContentHalf a ↔ ∃ c d : Primary p q,
      fusionCoeff c d a ≠ 0 ∧ s = ((c.weight - d.weight : ℚ) : AddCircle (1 / 2 : ℚ)) := by
  rw [spinContentHalf_def]; rfl

theorem addCircle_one_coe_eq_iff (x y : ℚ) :
    ((x : ℚ) : AddCircle (1 : ℚ)) = ((y : ℚ) : AddCircle (1 : ℚ)) ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa [zsmul_eq_mul] using hn.symm
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩

theorem addCircle_half_coe_eq_iff (x y : ℚ) :
    ((x : ℚ) : AddCircle (1 / 2 : ℚ)) = ((y : ℚ) : AddCircle (1 / 2 : ℚ)) ↔
      ∃ n : ℤ, x - y = (n : ℚ) / 2 := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := hn.symm
    simp only [zsmul_eq_mul] at h
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul]
    linarith

theorem addCircle_half_coe_neg_half :
    ((-1 / 2 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [addCircle_one_coe_eq_iff]
  exact ⟨-1, by norm_num⟩

theorem spinContentHalf_subset_of_spinContent_subset {p₁ q₁ p₂ q₂ : ℕ}
    {a₁ : Primary p₁ q₁} {a₂ : Primary p₂ q₂}
    (h : spinContent a₁ ⊆ spinContent a₂) :
    spinContentHalf a₁ ⊆ spinContentHalf a₂ := by
  intro s hs
  rw [mem_spinContentHalf_iff] at hs ⊢
  rcases hs with ⟨c, d, hne, rfl⟩
  have hs1 : ((c.weight - d.weight : ℚ) : AddCircle (1 : ℚ)) ∈ spinContent a₁ := by
    rw [mem_spinContent_iff]; exact ⟨c, d, hne, rfl⟩
  have hs2 := h hs1
  rw [mem_spinContent_iff] at hs2
  rcases hs2 with ⟨c', d', hne', heq⟩
  refine ⟨c', d', hne', ?_⟩
  rcases (addCircle_one_coe_eq_iff _ _).mp heq with ⟨n, hn⟩
  rw [addCircle_half_coe_eq_iff]
  exact ⟨2 * n, by push_cast; linarith⟩

/-- Weight difference identity $h_{r, s} - h_{q - r, s} = (2r - q)(p - 2s) / 4$. -/
theorem kacWeight_sub_z2_partner {p q r s : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : r ≤ q) :
    kacWeight p q r s - kacWeight p q (q - r) s =
      ((2 * (r : ℚ) - q) * ((p : ℚ) - 2 * s)) / 4 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [kacWeight_def]
  rw [Nat.cast_sub hr]
  field_simp [hp0, hq0]
  ring

private lemma z2Line_weight_diff_mem {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    {s : AddCircle (1 : ℚ)} (hs : s ∈ spinContent (Primary.z2Line hp hq)) :
    ∃ x : KacIdx p q,
      s = ((((2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [mem_spinContent_iff] at hs
  rcases hs with ⟨c, d, hne, rfl⟩
  rw [fusionCoeff_z2Line_ne_zero_iff hpq hp hq] at hne
  rcases hne with ⟨x, rfl, rfl⟩
  refine ⟨x, ?_⟩
  rw [Primary.weight_mk, Primary.weight_mk, kacWeight_sub_z2_partner (by omega) (by omega)
    x.hr_lt.le]

/-- Spin content of $\mathcal{H}_{L_{(q-1, 1)}}$ when `p` and `q` are both odd (`≥ 3`):
$\{\pm \frac{1}{4}\}$ (signaling the $\mathbb{Z}_2$ 't Hooft anomaly, Section 2.2). -/
theorem spinContent_z2Line_anomalous {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hp_odd : Odd p) (hq_odd : Odd q) :
    spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) =
      {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((-1 / 4 : ℚ) : AddCircle (1 : ℚ))} := by
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rcases z2Line_weight_diff_mem hpq (by omega) (by omega) hs with ⟨x, rfl⟩
    rcases hp_odd with ⟨a, rfl⟩
    rcases hq_odd with ⟨b, rfl⟩
    set M : ℤ := (2 * (x.r : ℤ) - (2 * (b : ℤ) + 1)) * (2 * (a : ℤ) + 1 - 2 * x.s)
    have hM_odd : Odd M := by
      refine Odd.mul ?_ ?_
      · refine ⟨(x.r : ℤ) - b - 1, by ring⟩
      · refine ⟨(a : ℤ) - x.s, by ring⟩
    rcases Int.even_or_odd ((M - 1) / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [addCircle_one_coe_eq_iff]
      refine ⟨k, ?_⟩
      have hZ : M = 4 * k + 1 := by rcases hM_odd with ⟨m, hm⟩; omega
      have hQ := congrArg (Int.cast (R := ℚ)) hZ
      dsimp only [M] at hQ
      push_cast at hQ ⊢
      rw [hQ]
      ring
    · right
      rw [addCircle_one_coe_eq_iff]
      have hZ : M = 4 * k + 3 := by rcases hM_odd with ⟨m, hm⟩; omega
      have hQ := congrArg (Int.cast (R := ℚ)) hZ
      dsimp only [M] at hQ
      refine ⟨k + 1, ?_⟩
      push_cast at hQ ⊢
      rw [hQ]
      ring
  · have hx_in : ∀ x : KacIdx p q,
        ((((2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
      intro x
      let d : KacIdx p q := ⟨q - x.r, x.s, by have := x.hr_lt; omega,
        by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩
      rw [mem_spinContent_iff]
      refine ⟨Primary.mk x, Primary.mk d, ?_, ?_⟩
      · rw [fusionCoeff_z2Line_ne_zero_iff hpq (by omega) (by omega)]
        exact ⟨x, rfl, rfl⟩
      · rw [Primary.weight_mk, Primary.weight_mk,
          kacWeight_sub_z2_partner (by omega) (by omega) x.hr_lt.le]
    have hmem1 : ∃ x : KacIdx p q,
        ((((2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) =
          ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ∨
        ((((2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) =
          ((-1 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
      let x0 : KacIdx p q := ⟨1, 1, le_rfl, by omega, le_rfl, by omega⟩
      rcases hp_odd with ⟨a, rfl⟩
      rcases hq_odd with ⟨b, rfl⟩
      set M : ℤ := (2 * (x0.r : ℤ) - (2 * (b : ℤ) + 1)) * (2 * (a : ℤ) + 1 - 2 * x0.s)
      have hM_odd : Odd M := by
        refine Odd.mul ?_ ?_
        · refine ⟨(x0.r : ℤ) - b - 1, by ring⟩
        · refine ⟨(a : ℤ) - x0.s, by ring⟩
      rcases Int.even_or_odd ((M - 1) / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨x0, Or.inl ?_⟩
        rw [addCircle_one_coe_eq_iff]
        have hZ : M = 4 * k + 1 := by rcases hM_odd with ⟨m, hm⟩; omega
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        dsimp only [M] at hQ
        refine ⟨k, ?_⟩
        push_cast at hQ ⊢
        rw [hQ]
        ring
      · refine ⟨x0, Or.inr ?_⟩
        rw [addCircle_one_coe_eq_iff]
        have hZ : M = 4 * k + 3 := by rcases hM_odd with ⟨m, hm⟩; omega
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        dsimp only [M] at hQ
        refine ⟨k + 1, ?_⟩
        push_cast at hQ ⊢
        rw [hQ]
        ring
    have hneg_eq : ((-1 / 4 : ℚ) : AddCircle (1 : ℚ)) = -((1 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [← AddCircle.coe_neg]; ring_nf
    rcases hmem1 with ⟨x0, h0 | h0⟩
    · have hpos : ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
        rw [← h0]; exact hx_in x0
      have hneg : ((-1 / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
        rw [hneg_eq]; exact neg_mem_spinContent hpos
      rintro (rfl | rfl) <;> assumption
    · have hneg : ((-1 / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
        rw [← h0]; exact hx_in x0
      have hpos : ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
          spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
        have h1 : -((-1 / 4 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) := by
          rw [hneg_eq, neg_neg]
        rw [← h1]; exact neg_mem_spinContent hneg
      rintro (rfl | rfl) <;> assumption

/-- Spin content of $\mathcal{H}_{L_{(q-1, 1)}}$ when `p` or `q` is even (`p, q ≥ 3`):
$\{0, \frac{1}{2}\}$ (i.e. $\{0, \pm \frac{1}{2}\} \pmod{\mathbb{Z}}$). -/
theorem spinContent_z2Line_nonanomalous {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 3 ≤ p)
    (hq : 3 ≤ q) (heven : Even p ∨ Even q) :
    spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) =
      {(0 : AddCircle (1 : ℚ)), ((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := by
  have hx_in : ∀ x : KacIdx p q,
      ((((2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) ∈
        spinContent (Primary.z2Line (p := p) (q := q) (by omega) (by omega)) := by
    intro x
    let d : KacIdx p q := ⟨q - x.r, x.s, by have := x.hr_lt; omega,
      by have := x.hr_pos; have := x.hr_lt; omega, x.hs_pos, x.hs_lt⟩
    rw [mem_spinContent_iff]
    refine ⟨Primary.mk x, Primary.mk d, ?_, ?_⟩
    · rw [fusionCoeff_z2Line_ne_zero_iff hpq (by omega) (by omega)]
      exact ⟨x, rfl, rfl⟩
    · rw [Primary.weight_mk, Primary.weight_mk,
        kacWeight_sub_z2_partner (by omega) (by omega) x.hr_lt.le]
  ext s
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hs
    rcases z2Line_weight_diff_mem hpq (by omega) (by omega) hs with ⟨x, rfl⟩
    have heven2 : (2 : ℤ) ∣ (2 * (x.r : ℤ) - q) * ((p : ℤ) - 2 * x.s) := by
      rcases heven with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨(2 * (x.r : ℤ) - q) * (a - x.s), ?_⟩
        push_cast; ring
      · refine ⟨((x.r : ℤ) - b) * ((p : ℤ) - 2 * x.s), ?_⟩
        push_cast; ring
    rcases heven2 with ⟨m, hm⟩
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      change _ = ((0 : ℚ) : AddCircle (1 : ℚ))
      rw [addCircle_one_coe_eq_iff]
      refine ⟨k, ?_⟩
      have hZ : (2 * (x.r : ℤ) - q) * ((p : ℤ) - 2 * x.s) = 4 * k := by linarith
      have hQ : (2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s) = 4 * (k : ℚ) := by exact_mod_cast hZ
      linarith
    · right
      rw [addCircle_one_coe_eq_iff]
      refine ⟨k, ?_⟩
      have hZ : (2 * (x.r : ℤ) - q) * ((p : ℤ) - 2 * x.s) = 4 * k + 2 := by linarith
      have hQ : (2 * (x.r : ℚ) - q) * ((p : ℚ) - 2 * x.s) = 4 * (k : ℚ) + 2 := by
        exact_mod_cast hZ
      linarith
  · rintro (rfl | rfl)
    · rcases heven with ⟨a, ha⟩ | ⟨b, hb⟩
      · have ha2 : 2 ≤ a := by omega
        let x0 : KacIdx p q := ⟨1, a, le_rfl, by omega, by omega, by omega⟩
        have h0 : ((((2 * (x0.r : ℚ) - q) * ((p : ℚ) - 2 * x0.s)) / 4 : ℚ) :
            AddCircle (1 : ℚ)) = 0 := by
          have hp2 : (p : ℚ) = 2 * x0.s := by simp only [x0]; push_cast [ha]; ring
          rw [hp2]; norm_num
        rw [← h0]; exact hx_in x0
      · have hb2 : 2 ≤ b := by omega
        let x0 : KacIdx p q := ⟨b, 1, by omega, by omega, le_rfl, by omega⟩
        have h0 : ((((2 * (x0.r : ℚ) - q) * ((p : ℚ) - 2 * x0.s)) / 4 : ℚ) :
            AddCircle (1 : ℚ)) = 0 := by
          have hq2 : (q : ℚ) = 2 * x0.r := by simp only [x0]; push_cast [hb]; ring
          rw [hq2]; norm_num
        rw [← h0]; exact hx_in x0
    · rcases heven with hp_ev | hq_ev
      · have hqo : Odd q := by
          by_contra h
          rw [Nat.not_odd_iff_even] at h
          exact Nat.not_coprime_of_dvd_of_dvd (by decide)
            (even_iff_two_dvd.mp hp_ev) (even_iff_two_dvd.mp h) hpq
        rcases hp_ev with ⟨a, rfl⟩
        rcases hqo with ⟨b, rfl⟩
        have ha2 : 2 ≤ a := by omega
        let x0 : KacIdx (a + a) (2 * b + 1) :=
          ⟨1, a + 1, le_rfl, by omega, by omega, by omega⟩
        have hhalf : ((((2 * (x0.r : ℚ) - (2 * b + 1 : ℕ)) *
            (((a + a : ℕ) : ℚ) - 2 * x0.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) =
              ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
          rw [addCircle_one_coe_eq_iff]
          refine ⟨b - 1, ?_⟩
          simp only [x0, Nat.cast_one, Nat.cast_add]
          push_cast
          ring
        rw [← hhalf]; exact hx_in x0
      · have hpo : Odd p := by
          by_contra h
          rw [Nat.not_odd_iff_even] at h
          exact Nat.not_coprime_of_dvd_of_dvd (by decide)
            (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp hq_ev) hpq
        rcases hpo with ⟨a, rfl⟩
        rcases hq_ev with ⟨b, rfl⟩
        have hb2 : 2 ≤ b := by omega
        let x0 : KacIdx (2 * a + 1) (b + b) :=
          ⟨b + 1, 1, by omega, by omega, le_rfl, by omega⟩
        have hhalf : ((((2 * (x0.r : ℚ) - (b + b : ℕ)) *
            (((2 * a + 1 : ℕ) : ℚ) - 2 * x0.s)) / 4 : ℚ) : AddCircle (1 : ℚ)) =
              ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
          rw [addCircle_one_coe_eq_iff]
          refine ⟨a - 1, ?_⟩
          simp only [x0, Nat.cast_one, Nat.cast_add]
          push_cast
          ring
        rw [← hhalf]; exact hx_in x0

end Papers.arxiv_2407_21353
