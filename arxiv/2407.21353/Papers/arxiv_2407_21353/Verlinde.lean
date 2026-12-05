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

public import Papers.arxiv_2407_21353.ModularSMatrix

/-!
# Primary Fusion Rules, Verlinde Formula, Verlinde Action, and Quantum Dimensions

Formalizes identified Virasoro primary fusion multiplicities `fusionCoeff` on `Primary p q`,
proves the Verlinde character law and Verlinde formula $N_{ab}^c = \sum_d S_{ad} S_{bd} S_{dc} /
S_{0d}$, defines Verlinde defect line eigenvalues `verlindeAction` and quantum dimensions `qdim`,
and evaluates $d_{(r, 1)}$ and $d_{(2, 1)} = -2 \cos(\pi p / q)$.

## Main declarations

- `Papers.arxiv_2407_21353.fusionCoeff`, `Papers.arxiv_2407_21353.verlinde_character_law`,
  `Papers.arxiv_2407_21353.verlinde_formula`.
- `Papers.arxiv_2407_21353.verlindeAction`, `Papers.arxiv_2407_21353.verlindeAction_mul`.
- `Papers.arxiv_2407_21353.qdim`, `Papers.arxiv_2407_21353.qdim_firstRow`,
  `Papers.arxiv_2407_21353.qdim_two_one`.

## Source correspondence

- `minimalmodelRGflow.tex` (`arXiv:2407.21353v1`, §2.1 & §3.1):
  - Eq. `\label{TDLonOP}`: `verlindeAction`, `verlindeAction_mul`.
  - Eq. `\label{quantumdim}`: `qdim`, `qdim_firstRow`, `qdim_two_one`.
  - Eq. `\label{fusionL}` & Eq. `\label{Verlinde}`: `fusionCoeff`, `verlinde_formula`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_21353

theorem rawFusion_flip_both_eq_zero {p q : ℕ} (hpq : Nat.Coprime p q) (a b c : KacIdx p q) :
    ¬ (rawFusion p q a b c = 1 ∧ rawFusion p q a b c.flip = 1) := by
  rintro ⟨h1, h2⟩
  simp only [rawFusion_def] at h1 h2
  have h1r : su2Channel q a.r b.r c.r = 1 := by
    have := su2Channel_le_one q a.r b.r c.r
    have := su2Channel_le_one p a.s b.s c.s
    nlinarith
  have h1s : su2Channel p a.s b.s c.s = 1 := by
    have := su2Channel_le_one q a.r b.r c.r
    have := su2Channel_le_one p a.s b.s c.s
    nlinarith
  have h2r : su2Channel q a.r b.r c.flip.r = 1 := by
    have := su2Channel_le_one q a.r b.r c.flip.r
    have := su2Channel_le_one p a.s b.s c.flip.s
    nlinarith
  have h2s : su2Channel p a.s b.s c.flip.s = 1 := by
    have := su2Channel_le_one q a.r b.r c.flip.r
    have := su2Channel_le_one p a.s b.s c.flip.s
    nlinarith
  rw [su2Channel_eq_one_iff] at h1r h1s h2r h2s
  simp only [KacIdx.flip_r, KacIdx.flip_s] at h2r h2s
  have hqr : 2 ∣ q := by have := c.hr_lt.le; omega
  have hps : 2 ∣ p := by have := c.hs_lt.le; omega
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) hps hqr hpq

private def fusionAux {p q : ℕ} (x y : KacIdx p q) : Primary p q → ℕ :=
  Quotient.lift (fun z : KacIdx p q ↦ rawFusion p q x y z + rawFusion p q x y z.flip) (by
    intro z₁ z₂ hz
    rcases hz with rfl | rfl
    · rfl
    · rw [KacIdx.flip_flip, add_comm])

/-- Primary fusion multiplicity $N_{ab}^c$ on identified primaries `Primary p q`. -/
def fusionCoeff {p q : ℕ} (a b c : Primary p q) : ℕ :=
  Quotient.lift₂ fusionAux (by
    intro x₁ y₁ x₂ y₂ hx hy
    funext c
    induction c using Primary.ind with | h z =>
    change rawFusion p q x₁ y₁ z + rawFusion p q x₁ y₁ z.flip =
      rawFusion p q x₂ y₂ z + rawFusion p q x₂ y₂ z.flip
    have step1 :
        rawFusion p q x₁ y₁ z + rawFusion p q x₁ y₁ z.flip =
          rawFusion p q x₂ y₁ z + rawFusion p q x₂ y₁ z.flip := by
      rcases hx with rfl | rfl
      · rfl
      · have h1 := rawFusion_flip_left_out x₂ y₁ z.flip
        have h2 := rawFusion_flip_left_out x₂ y₁ z
        simp only [KacIdx.flip_flip] at h1
        rw [h1, h2, add_comm]
    have step2 :
        rawFusion p q x₂ y₁ z + rawFusion p q x₂ y₁ z.flip =
          rawFusion p q x₂ y₂ z + rawFusion p q x₂ y₂ z.flip := by
      rcases hy with rfl | rfl
      · rfl
      · have h1 := rawFusion_flip_right_out x₂ y₂ z.flip
        have h2 := rawFusion_flip_right_out x₂ y₂ z
        simp only [KacIdx.flip_flip] at h1
        rw [h1, h2, add_comm]
    exact step1.trans step2) a b c

@[simp]
theorem fusionCoeff_mk {p q : ℕ} (a b c : KacIdx p q) :
    fusionCoeff (Primary.mk a) (Primary.mk b) (Primary.mk c) =
      rawFusion p q a b c + rawFusion p q a b c.flip := by
  unfold fusionCoeff fusionAux
  rw [Primary.mk_def, Primary.mk_def, Primary.mk_def]
  rfl

theorem fusionCoeff_le_one {p q : ℕ} (hpq : Nat.Coprime p q) (a b c : Primary p q) :
    fusionCoeff a b c ≤ 1 := by
  induction a using Primary.ind with | h x =>
  induction b using Primary.ind with | h y =>
  induction c using Primary.ind with | h z =>
  rw [fusionCoeff_mk]
  have h1 := rawFusion_le_one p q x y z
  have h2 := rawFusion_le_one p q x y z.flip
  have hne := rawFusion_flip_both_eq_zero hpq x y z
  omega

theorem fusionCoeff_comm {p q : ℕ} (a b c : Primary p q) :
    fusionCoeff a b c = fusionCoeff b a c := by
  induction a using Primary.ind with | h x =>
  induction b using Primary.ind with | h y =>
  induction c using Primary.ind with | h z =>
  rw [fusionCoeff_mk, fusionCoeff_mk, rawFusion_comm p q x y z, rawFusion_comm p q x y z.flip]

theorem fusionCoeff_symm_out {p q : ℕ} (a b c : Primary p q) :
    fusionCoeff a b c = fusionCoeff a c b := by
  induction a using Primary.ind with | h x =>
  induction b using Primary.ind with | h y =>
  induction c using Primary.ind with | h z =>
  rw [fusionCoeff_mk, fusionCoeff_mk]
  simp only [rawFusion_def]
  have h1 :
      su2Channel q x.r y.r z.r * su2Channel p x.s y.s z.s =
        su2Channel q x.r z.r y.r * su2Channel p x.s z.s y.s := by
    rw [su2Channel_symm_out x.r y.r z.r x.hr_pos x.hr_lt y.hr_pos y.hr_lt z.hr_pos z.hr_lt,
      su2Channel_symm_out x.s y.s z.s x.hs_pos x.hs_lt y.hs_pos y.hs_lt z.hs_pos z.hs_lt]
  have h2 :
      su2Channel q x.r y.r z.flip.r * su2Channel p x.s y.s z.flip.s =
        su2Channel q x.r z.r y.flip.r * su2Channel p x.s z.s y.flip.s := by
    simp only [KacIdx.flip_r, KacIdx.flip_s]
    have hr :
        su2Channel q x.r y.r (q - z.r) = su2Channel q x.r z.r (q - y.r) := by
      rw [su2Channel_symm_out x.r y.r (q - z.r) x.hr_pos x.hr_lt y.hr_pos y.hr_lt
        z.flip.hr_pos z.flip.hr_lt]
      rw [← su2Channel_flip_both x.r (q - z.r) y.r x.hr_pos x.hr_lt
        z.flip.hr_pos z.flip.hr_lt y.hr_pos y.hr_lt]
      have hzrr : q - (q - z.r) = z.r := by have := z.hr_lt.le; omega
      rw [hzrr, ← su2Channel_flip_left_right x.r z.r (q - y.r) x.hr_pos x.hr_lt
        z.hr_pos z.hr_lt y.flip.hr_pos y.flip.hr_lt]
      have hyrr : q - (q - y.r) = y.r := by have := y.hr_lt.le; omega
      rw [hyrr]
    have hs :
        su2Channel p x.s y.s (p - z.s) = su2Channel p x.s z.s (p - y.s) := by
      rw [su2Channel_symm_out x.s y.s (p - z.s) x.hs_pos x.hs_lt y.hs_pos y.hs_lt
        z.flip.hs_pos z.flip.hs_lt]
      rw [← su2Channel_flip_both x.s (p - z.s) y.s x.hs_pos x.hs_lt
        z.flip.hs_pos z.flip.hs_lt y.hs_pos y.hs_lt]
      have hzss : p - (p - z.s) = z.s := by have := z.hs_lt.le; omega
      rw [hzss, ← su2Channel_flip_left_right x.s z.s (p - y.s) x.hs_pos x.hs_lt
        z.hs_pos z.hs_lt y.flip.hs_pos y.flip.hs_lt]
      have hyss : p - (p - y.s) = y.s := by have := y.hs_lt.le; omega
      rw [hyss]
    rw [hr, hs]
  rw [h1, h2]

theorem fusionCoeff_vac_left {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (b c : Primary p q) :
    fusionCoeff (Primary.vac hp hq) b c = if b = c then 1 else 0 := by
  induction b using Primary.ind with | h y =>
  induction c using Primary.ind with | h z =>
  rw [Primary.vac_eq_mk, fusionCoeff_mk, rawFusion_vac_left, rawFusion_vac_left]
  by_cases hyz : y = z
  · subst hyz
    have hneq : ¬ (y = y.flip) := by
      intro h
      have hr : y.r = q - y.r := congrArg KacIdx.r h
      have hs : y.s = p - y.s := congrArg KacIdx.s h
      have hq2 : 2 ∣ q := by omega
      have hp2 : 2 ∣ p := by omega
      exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
    simp [hneq]
  · by_cases hyf : y = z.flip
    · subst hyf
      have hneq : z.flip ≠ z := by
        intro h
        have hr : q - z.r = z.r := congrArg KacIdx.r h
        have hs : p - z.s = z.s := congrArg KacIdx.s h
        have hq2 : 2 ∣ q := by omega
        have hp2 : 2 ∣ p := by omega
        exact Nat.not_coprime_of_dvd_of_dvd (by decide) hp2 hq2 hpq
      have hmk : Primary.mk z.flip = Primary.mk z := Primary.mk_flip z
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hmk hn), zero_add]
    · have hmk : Primary.mk y ≠ Primary.mk z := by
        intro h
        rw [Primary.mk_eq_iff] at h
        tauto
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyz),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyf),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), add_zero]

theorem fusionCoeff_vac_right {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a c : Primary p q) :
    fusionCoeff a (Primary.vac hp hq) c = if a = c then 1 else 0 := by
  rw [fusionCoeff_comm, fusionCoeff_vac_left hpq hp hq]

private lemma sum_su2Channel_sin {p q r m k : ℕ} (hr1 : 1 ≤ r) (hrq : r < q)
    (hm1 : 1 ≤ m) (hmq : m < q) (hk1 : 1 ≤ k) (hkq : k < q) :
    Real.sin (Real.pi * (p : ℝ) / q * r * k) * Real.sin (Real.pi * (p : ℝ) / q * m * k) =
      Real.sin (Real.pi * (p : ℝ) / q * k) *
        ∑ u ∈ Finset.Ico 1 q,
          (su2Channel q r m u : ℝ) * Real.sin (Real.pi * (p : ℝ) / q * u * k) := by
  let θ : ℝ := Real.pi * (p : ℝ) / q * k
  let L : ℕ := 1 + Int.natAbs ((r : ℤ) - m)
  let d : ℕ := min (min r m - 1) (q - 1 - max r m)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_eq : ∀ u : ℕ, Real.pi * (p : ℝ) / q * u * k = (u : ℝ) * θ := fun u ↦ by
    dsimp [θ]; ring
  have hsum_eq :
      ∑ u ∈ Finset.Ico 1 q, (su2Channel q r m u : ℝ) * Real.sin ((u : ℝ) * θ) =
        ∑ t ∈ Finset.range (d + 1), Real.sin (((L + 2 * t : ℕ) : ℝ) * θ) := by
    have hite :
        ∑ u ∈ Finset.Ico 1 q, (su2Channel q r m u : ℝ) * Real.sin ((u : ℝ) * θ) =
          ∑ u ∈ Finset.Ico 1 q,
            if su2Channel q r m u = 1 then Real.sin ((u : ℝ) * θ) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hle : su2Channel q r m u ≤ 1 := su2Channel_le_one q r m u
      split_ifs with h
      · rw [h, Nat.cast_one, one_mul]
      · have h0 : su2Channel q r m u = 0 := by omega
        rw [h0, Nat.cast_zero, zero_mul]
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ ↦ (u - L) / 2) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Ico, su2Channel_eq_one_iff] at hu
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_filter, Finset.mem_Ico, su2Channel_eq_one_iff] at hu₁ hu₂
      omega
    · rw [Finset.mem_range] at ht
      refine ⟨L + 2 * t, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico, su2Channel_eq_one_iff]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · rw [Finset.mem_filter, Finset.mem_Ico, su2Channel_eq_one_iff] at hu
      congr 1
      have : L + 2 * ((u - L) / 2) = u := by omega
      rw [this]
  have htel :
      2 * Real.sin θ * ∑ t ∈ Finset.range (d + 1), Real.sin (((L + 2 * t : ℕ) : ℝ) * θ) =
        Real.cos (((L - 1 : ℕ) : ℝ) * θ) -
          Real.cos (((L + 2 * d + 1 : ℕ) : ℝ) * θ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ t : ℕ,
        2 * Real.sin θ * Real.sin (((L + 2 * t : ℕ) : ℝ) * θ) =
          Real.cos (((L - 1 + 2 * t : ℕ) : ℝ) * θ) -
            Real.cos (((L - 1 + 2 * (t + 1) : ℕ) : ℝ) * θ) := by
      intro t
      have hL1 : 1 ≤ L := by dsimp [L]; omega
      have h1 : (((L - 1 + 2 * t : ℕ) : ℝ) * θ) = (((L + 2 * t : ℕ) : ℝ) * θ) - θ := by
        rw [Nat.cast_add, Nat.cast_sub hL1]; push_cast; ring
      have h2 : (((L - 1 + 2 * (t + 1) : ℕ) : ℝ) * θ) = (((L + 2 * t : ℕ) : ℝ) * θ) + θ := by
        rw [Nat.cast_add, Nat.cast_sub hL1]; push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    simp_rw [hterm]
    have hsub := Finset.sum_range_sub'
      (fun t ↦ Real.cos (((L - 1 + 2 * t : ℕ) : ℝ) * θ)) (d + 1)
    have h0 : L - 1 + 2 * 0 = L - 1 := by omega
    have h1 : L - 1 + 2 * (d + 1) = L + 2 * d + 1 := by dsimp [L]; omega
    rw [h0, h1] at hsub
    exact hsub
  have hcosL :
      Real.cos (((L - 1 : ℕ) : ℝ) * θ) = Real.cos (((r : ℝ) - m) * θ) := by
    rcases le_total r m with hrm | hmr
    · have hL : L - 1 = m - r := by dsimp [L]; omega
      rw [hL, Nat.cast_sub hrm]
      have hneg : ((m : ℝ) - r) * θ = -(((r : ℝ) - m) * θ) := by ring
      rw [hneg, Real.cos_neg]
    · have hL : L - 1 = r - m := by dsimp [L]; omega
      rw [hL, Nat.cast_sub hmr]
  have hcosU :
      Real.cos (((L + 2 * d + 1 : ℕ) : ℝ) * θ) = Real.cos (((r : ℝ) + m) * θ) := by
    by_cases hsum : r + m ≤ q
    · have hU : L + 2 * d + 1 = r + m := by dsimp [L, d]; omega
      rw [hU, Nat.cast_add]
    · have hU : L + 2 * d + 1 = 2 * q - (r + m) := by dsimp [L, d]; omega
      rw [hU, Nat.cast_sub (by omega : r + m ≤ 2 * q)]
      have harg :
          (((2 * q : ℕ) : ℝ) - ((r + m : ℕ) : ℝ)) * θ =
            -(((r : ℝ) + m) * θ) + (((p * k : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [θ]
        push_cast
        field_simp [hq0]
        ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have h2 :
      2 * (Real.sin (((r : ℝ) * θ)) * Real.sin (((m : ℝ) * θ))) =
        2 * (Real.sin θ *
          ∑ u ∈ Finset.Ico 1 q, (su2Channel q r m u : ℝ) * Real.sin ((u : ℝ) * θ)) := by
    rw [hsum_eq]
    calc
      2 * (Real.sin ((r : ℝ) * θ) * Real.sin ((m : ℝ) * θ))
        = Real.cos (((r : ℝ) - m) * θ) - Real.cos (((r : ℝ) + m) * θ) := by
          have ha : ((r : ℝ) - m) * θ = (r : ℝ) * θ - (m : ℝ) * θ := by ring
          have hb : ((r : ℝ) + m) * θ = (r : ℝ) * θ + (m : ℝ) * θ := by ring
          rw [ha, hb, Real.cos_sub, Real.cos_add]
          ring
      _ = Real.cos (((L - 1 : ℕ) : ℝ) * θ) -
            Real.cos (((L + 2 * d + 1 : ℕ) : ℝ) * θ) := by
          rw [hcosL, hcosU]
      _ = 2 * (Real.sin θ *
            ∑ t ∈ Finset.range (d + 1), Real.sin (((L + 2 * t : ℕ) : ℝ) * θ)) := by
          rw [← htel]
          ring
  simp_rw [harg_eq]
  linarith

/-- Verlinde eigenvalue identity `S_{ad} S_{bd} / S_{0d} = ∑_c N_{ab}^c S_{cd}` on `Primary p q`. -/
theorem verlinde_character_law {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a b d : Primary p q) :
    a.sMatrix d * b.sMatrix d / (Primary.vac hp hq).sMatrix d =
      ∑ c : Primary p q, (fusionCoeff a b c : ℝ) * c.sMatrix d := by
  induction a using Primary.ind with | h x =>
  induction b using Primary.ind with | h y =>
  induction d using Primary.ind with | h z =>
  let f : KacIdx p q → ℝ := fun u ↦ (rawFusion p q x y u : ℝ) * modularS p q u z
  have hrhs1 :
      ∑ c : Primary p q,
          (fusionCoeff (Primary.mk x) (Primary.mk y) c : ℝ) * c.sMatrix (Primary.mk z) =
        ∑ u : FundDomain p q,
          ((rawFusion p q x y u.1 : ℝ) + rawFusion p q x y u.1.flip) * modularS p q u.1 z := by
    rw [← Equiv.sum_comp (fundDomainEquivPrimary hpq)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [fundDomainEquivPrimary_apply, fusionCoeff_mk, Primary.sMatrix_mk]
    push_cast; rfl
  have hrhs2 :
      ∑ u : FundDomain p q,
          ((rawFusion p q x y u.1 : ℝ) + rawFusion p q x y u.1.flip) * modularS p q u.1 z =
        ∑ u : KacIdx p q, f u := by
    classical
    have huniv :
        ∑ u : KacIdx p q, f u =
          (∑ u ∈ Finset.univ.filter (IsFundDomain p q), f u) +
            ∑ u ∈ Finset.univ.filter (fun w : KacIdx p q ↦ ¬ IsFundDomain p q w), f u := by
      have hdisj : Disjoint
          (Finset.univ.filter (IsFundDomain p q))
          (Finset.univ.filter (fun w : KacIdx p q ↦ ¬ IsFundDomain p q w)) :=
        Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h
      have hunion :
          Finset.univ.filter (IsFundDomain p q) ∪
            Finset.univ.filter (fun w : KacIdx p q ↦ ¬ IsFundDomain p q w) = Finset.univ := by
        ext w; simp [em]
      calc ∑ u : KacIdx p q, f u
          = ∑ u ∈ (Finset.univ.filter (IsFundDomain p q) ∪
              Finset.univ.filter (fun w : KacIdx p q ↦ ¬ IsFundDomain p q w)), f u := by
            rw [hunion]
        _ = _ := Finset.sum_union hdisj
    have hpos :
        ∑ u : FundDomain p q, f u.1 =
          ∑ u ∈ Finset.univ.filter (IsFundDomain p q), f u := by
      rw [← Finset.sum_subtype (Finset.univ.filter (IsFundDomain p q))
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f]
    have hneg :
        ∑ u ∈ Finset.univ.filter (fun w : KacIdx p q ↦ ¬ IsFundDomain p q w), f u =
          ∑ u ∈ Finset.univ.filter (IsFundDomain p q),
            (rawFusion p q x y u.flip : ℝ) * modularS p q u z := by
      refine Finset.sum_bij (fun w _ ↦ w.flip) (fun w hw ↦ ?_)
        (fun w₁ _ w₂ _ h ↦ KacIdx.flip_injective p q h) (fun w hw ↦ ?_) (fun w _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (isFundDomain_flip_iff hpq w).mpr hw
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨w.flip, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ (isFundDomain_flip_iff hpq w).mp h hw⟩, by simp⟩
      · dsimp [f]; rw [KacIdx.flip_flip, modularS_flip_left]
    rw [huniv, hneg, ← hpos]
    have hsum2 :
        ∑ u : FundDomain p q, f u.1 +
            ∑ u ∈ Finset.univ.filter (IsFundDomain p q),
              (rawFusion p q x y u.flip : ℝ) * modularS p q u z =
          ∑ u : FundDomain p q,
            (f u.1 + (rawFusion p q x y u.1.flip : ℝ) * modularS p q u.1 z) := by
      have hpos2 :
          ∑ u : FundDomain p q, (rawFusion p q x y u.1.flip : ℝ) * modularS p q u.1 z =
            ∑ u ∈ Finset.univ.filter (IsFundDomain p q),
              (rawFusion p q x y u.flip : ℝ) * modularS p q u z := by
        rw [← Finset.sum_subtype (Finset.univ.filter (IsFundDomain p q))
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun u ↦ (rawFusion p q x y u.flip : ℝ) * modularS p q u z)]
      rw [← hpos2, ← Finset.sum_add_distrib]
    rw [hsum2]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [f]; ring
  have hrhs3 :
      ∑ u : KacIdx p q, f u =
        (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
            (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s)) *
          (∑ ur ∈ Finset.Ico 1 q, (su2Channel q x.r y.r ur : ℝ) *
            Real.sin (Real.pi * (p : ℝ) / q * ur * z.r)) *
          (∑ us ∈ Finset.Ico 1 p, (su2Channel p x.s y.s us : ℝ) *
            Real.sin (Real.pi * (q : ℝ) / p * us * z.s)) := by
    rw [← Equiv.sum_comp (KacIdx.equivFinProd p q).symm, Fintype.sum_prod_type]
    have hbij1 : ∀ g : ℕ → ℝ,
        ∑ xr : Fin (q - 1), g (xr.1 + 1) = ∑ ur ∈ Finset.Ico 1 q, g ur := by
      intro g
      refine Finset.sum_bij (fun xr _ ↦ xr.1 + 1)
        (fun xr _ ↦ by rw [Finset.mem_Ico]; have := xr.2; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun ur hur ↦ by rw [Finset.mem_Ico] at hur; exact ⟨⟨ur - 1, by omega⟩,
          Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    have hbij2 : ∀ g : ℕ → ℝ,
        ∑ ys : Fin (p - 1), g (ys.1 + 1) = ∑ us ∈ Finset.Ico 1 p, g us := by
      intro g
      refine Finset.sum_bij (fun ys _ ↦ ys.1 + 1)
        (fun ys _ ↦ by rw [Finset.mem_Ico]; have := ys.2; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun us hus ↦ by rw [Finset.mem_Ico] at hus; exact ⟨⟨us - 1, by omega⟩,
          Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    calc
      ∑ xr : Fin (q - 1), ∑ ys : Fin (p - 1),
          f ((KacIdx.equivFinProd p q).symm (xr, ys))
        = ∑ xr : Fin (q - 1), ∑ ys : Fin (p - 1),
            (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
                (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s)) *
              ((su2Channel q x.r y.r (xr.1 + 1) : ℝ) *
                Real.sin (Real.pi * (p : ℝ) / q * (xr.1 + 1 : ℕ) * z.r)) *
              ((su2Channel p x.s y.s (ys.1 + 1) : ℝ) *
                Real.sin (Real.pi * (q : ℝ) / p * (ys.1 + 1 : ℕ) * z.s)) := by
          refine Finset.sum_congr rfl fun xr _ ↦ Finset.sum_congr rfl fun ys _ ↦ ?_
          dsimp [f]
          simp only [rawFusion_def, modularS_def, KacIdx.equivFinProd_symm_r,
            KacIdx.equivFinProd_symm_s]
          by_cases hr : su2Channel q x.r y.r (xr.1 + 1) = 1
          · by_cases hs : su2Channel p x.s y.s (ys.1 + 1) = 1
            · rw [su2Channel_eq_one_iff] at hr hs
              have hpow :
                  (-1 : ℝ) ^ (1 + (ys.1 + 1) * z.r + (xr.1 + 1) * z.s) =
                    (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s) := by
                apply neg_one_pow_eq_of_mod_two_eq
                have hs_mod : (ys.1 + 1) % 2 = (x.s + y.s + 1) % 2 := by omega
                have hr_mod : (xr.1 + 1) % 2 = (x.r + y.r + 1) % 2 := by omega
                simp [Nat.add_mod, Nat.mul_mod, hs_mod, hr_mod]
              rw [hpow]
              push_cast
              ring
            · have hs0 : su2Channel p x.s y.s (ys.1 + 1) = 0 := by
                have := su2Channel_le_one p x.s y.s (ys.1 + 1); omega
              simp [hs0]
          · have hr0 : su2Channel q x.r y.r (xr.1 + 1) = 0 := by
              have := su2Channel_le_one q x.r y.r (xr.1 + 1); omega
            simp [hr0]
      _ = (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
              (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s)) *
            (∑ xr : Fin (q - 1), (su2Channel q x.r y.r (xr.1 + 1) : ℝ) *
              Real.sin (Real.pi * (p : ℝ) / q * (xr.1 + 1 : ℕ) * z.r)) *
            (∑ ys : Fin (p - 1), (su2Channel p x.s y.s (ys.1 + 1) : ℝ) *
              Real.sin (Real.pi * (q : ℝ) / p * (ys.1 + 1 : ℕ) * z.s)) := by
          have hpull : ∀ (c : ℝ) (g₁ : Fin (q - 1) → ℝ) (g₂ : Fin (p - 1) → ℝ),
              ∑ xr : Fin (q - 1), ∑ ys : Fin (p - 1), c * g₁ xr * g₂ ys =
                c * (∑ xr : Fin (q - 1), g₁ xr) * (∑ ys : Fin (p - 1), g₂ ys) := by
            intro c g₁ g₂
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          exact hpull _ _ _
      _ = _ := by
          rw [hbij1 (fun ur ↦ (su2Channel q x.r y.r ur : ℝ) *
              Real.sin (Real.pi * (p : ℝ) / q * ur * z.r)),
            hbij2 (fun us ↦ (su2Channel p x.s y.s us : ℝ) *
              Real.sin (Real.pi * (q : ℝ) / p * us * z.s))]
  rw [hrhs1, hrhs2, hrhs3]
  have hr_sin := sum_su2Channel_sin (p := p) (q := q)
    x.hr_pos x.hr_lt y.hr_pos y.hr_lt z.hr_pos z.hr_lt
  have hs_sin := sum_su2Channel_sin (p := q) (q := p)
    x.hs_pos x.hs_lt y.hs_pos y.hs_lt z.hs_pos z.hs_lt
  have hs0_ne : modularS p q (KacIdx.vac hp hq) z ≠ 0 := modularS_vac_ne_zero hpq hp hq z
  rw [Primary.vac_eq_mk, Primary.sMatrix_mk, Primary.sMatrix_mk, Primary.sMatrix_mk]
  rw [div_eq_iff hs0_ne, eq_comm]
  have hS0 : modularS p q (KacIdx.vac hp hq) z =
      2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + z.r + z.s) *
        Real.sin (Real.pi * (p : ℝ) / q * z.r) *
        Real.sin (Real.pi * (q : ℝ) / p * z.s) := by
    simp [modularS_def, KacIdx.vac_r, KacIdx.vac_s]
  have hSx : modularS p q x z =
      2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + x.s * z.r + x.r * z.s) *
        Real.sin (Real.pi * (p : ℝ) / q * x.r * z.r) *
        Real.sin (Real.pi * (q : ℝ) / p * x.s * z.s) := modularS_def p q x z
  have hSy : modularS p q y z =
      2 * Real.sqrt (2 / ((p : ℝ) * q)) * (-1 : ℝ) ^ (1 + y.s * z.r + y.r * z.s) *
        Real.sin (Real.pi * (p : ℝ) / q * y.r * z.r) *
        Real.sin (Real.pi * (q : ℝ) / p * y.s * z.s) := modularS_def p q y z
  have hpow_tot :
      (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s) *
          (-1 : ℝ) ^ (1 + z.r + z.s) =
        (-1 : ℝ) ^ (1 + x.s * z.r + x.r * z.s) *
          (-1 : ℝ) ^ (1 + y.s * z.r + y.r * z.s) := by
    rw [← pow_add, ← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    ring_nf
    omega
  calc
    (2 * Real.sqrt (2 / ((p : ℝ) * q)) *
          (-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s)) *
        (∑ ur ∈ Finset.Ico 1 q, (su2Channel q x.r y.r ur : ℝ) *
          Real.sin (Real.pi * (p : ℝ) / q * ur * z.r)) *
        (∑ us ∈ Finset.Ico 1 p, (su2Channel p x.s y.s us : ℝ) *
          Real.sin (Real.pi * (q : ℝ) / p * us * z.s)) *
        modularS p q (KacIdx.vac hp hq) z
      = (2 * Real.sqrt (2 / ((p : ℝ) * q))) * (2 * Real.sqrt (2 / ((p : ℝ) * q))) *
          ((-1 : ℝ) ^ (1 + (x.s + y.s + 1) * z.r + (x.r + y.r + 1) * z.s) *
            (-1 : ℝ) ^ (1 + z.r + z.s)) *
          (Real.sin (Real.pi * (p : ℝ) / q * z.r) *
            ∑ ur ∈ Finset.Ico 1 q, (su2Channel q x.r y.r ur : ℝ) *
              Real.sin (Real.pi * (p : ℝ) / q * ur * z.r)) *
          (Real.sin (Real.pi * (q : ℝ) / p * z.s) *
            ∑ us ∈ Finset.Ico 1 p, (su2Channel p x.s y.s us : ℝ) *
              Real.sin (Real.pi * (q : ℝ) / p * us * z.s)) := by
          rw [hS0]; ring
    _ = (2 * Real.sqrt (2 / ((p : ℝ) * q))) * (2 * Real.sqrt (2 / ((p : ℝ) * q))) *
          ((-1 : ℝ) ^ (1 + x.s * z.r + x.r * z.s) *
            (-1 : ℝ) ^ (1 + y.s * z.r + y.r * z.s)) *
          (Real.sin (Real.pi * (p : ℝ) / q * x.r * z.r) *
            Real.sin (Real.pi * (p : ℝ) / q * y.r * z.r)) *
          (Real.sin (Real.pi * (q : ℝ) / p * x.s * z.s) *
            Real.sin (Real.pi * (q : ℝ) / p * y.s * z.s)) := by
          rw [hpow_tot, ← hr_sin, ← hs_sin]
    _ = modularS p q x z * modularS p q y z := by
          rw [hSx, hSy]; ring

/-- The Verlinde formula (Eq. `\label{Verlinde}`):
$N_{ab}^c = \sum_{d \in \Gamma} S_{ad} S_{bd} S_{dc} / S_{0d}$. -/
theorem verlinde_formula {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a b c : Primary p q) :
    ∑ d : Primary p q, a.sMatrix d * b.sMatrix d * c.sMatrix d /
        (Primary.vac hp hq).sMatrix d = (fusionCoeff a b c : ℝ) := by
  have hchar :
      ∑ d : Primary p q, a.sMatrix d * b.sMatrix d * c.sMatrix d /
          (Primary.vac hp hq).sMatrix d =
        ∑ d : Primary p q, (a.sMatrix d * b.sMatrix d / (Primary.vac hp hq).sMatrix d) *
          c.sMatrix d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hchar]
  simp_rw [verlinde_character_law hpq hp hq a b, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ m : Primary p q,
      ∑ d : Primary p q, (fusionCoeff a b m : ℝ) * m.sMatrix d * c.sMatrix d =
        (fusionCoeff a b m : ℝ) * (if m = c then 1 else 0) := by
    intro m
    calc
      ∑ d : Primary p q, (fusionCoeff a b m : ℝ) * m.sMatrix d * c.sMatrix d
        = (fusionCoeff a b m : ℝ) * ∑ d : Primary p q, m.sMatrix d * c.sMatrix d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
      _ = (fusionCoeff a b m : ℝ) * (if m = c then 1 else 0) := by
          rw [Primary.sMatrix_orthog hpq m c]
  simp_rw [hterm]
  simp

/-! ### Verlinde Line Action and Quantum Dimensions -/

/-- Eigenvalue action $L_a \ket{\phi_d} = (S_{ad} / S_{0d}) \ket{\phi_d}$ of a topological defect
line $L_a$ on a primary state $\ket{\phi_d}$ (Eq. `\label{TDLonOP}`). -/
noncomputable def verlindeAction {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a d : Primary p q) : ℝ :=
  a.sMatrix d / (Primary.vac hp hq).sMatrix d

theorem verlindeAction_def {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (a d : Primary p q) :
    verlindeAction hp hq a d = a.sMatrix d / (Primary.vac hp hq).sMatrix d := by
  unfold verlindeAction; rfl

theorem verlindeAction_vac_left {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (d : Primary p q) :
    verlindeAction hp hq (Primary.vac hp hq) d = 1 := by
  rw [verlindeAction_def, div_self (Primary.sMatrix_vac_ne_zero hpq hp hq d)]

/-- Verlinde defect line eigenvalues satisfy the fusion algebra
`L_a L_b = ∑_c N_{ab}^c L_c` on every primary state. -/
theorem verlindeAction_mul {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a b d : Primary p q) :
    verlindeAction hp hq a d * verlindeAction hp hq b d =
      ∑ c : Primary p q, (fusionCoeff a b c : ℝ) * verlindeAction hp hq c d := by
  have hs0 : (Primary.vac hp hq).sMatrix d ≠ 0 := Primary.sMatrix_vac_ne_zero hpq hp hq d
  simp only [verlindeAction_def]
  have heq :
      (a.sMatrix d / (Primary.vac hp hq).sMatrix d) *
          (b.sMatrix d / (Primary.vac hp hq).sMatrix d) =
        (a.sMatrix d * b.sMatrix d / (Primary.vac hp hq).sMatrix d) /
          (Primary.vac hp hq).sMatrix d := by
    field_simp [hs0]
  rw [heq, verlinde_character_law hpq hp hq a b d, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Quantum dimension $d_a = S_{a, 0} / S_{0, 0}$ of a Verlinde line $L_a$
(Eq. `\label{quantumdim}`). -/
noncomputable def qdim {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (a : Primary p q) : ℝ :=
  verlindeAction hp hq a (Primary.vac hp hq)

theorem qdim_eq_div {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (a : Primary p q) :
    qdim hp hq a = a.sMatrix (Primary.vac hp hq) /
      (Primary.vac hp hq).sMatrix (Primary.vac hp hq) := by
  unfold qdim; rw [verlindeAction_def]

theorem qdim_vac {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    qdim hp hq (Primary.vac hp hq) = 1 :=
  verlindeAction_vac_left hpq hp hq _

/-- Quantum dimensions satisfy the cluster-factorization fusion relation
`d_a d_b = ∑_c N_{ab}^c d_c`. -/
theorem qdim_mul {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a b : Primary p q) :
    qdim hp hq a * qdim hp hq b =
      ∑ c : Primary p q, (fusionCoeff a b c : ℝ) * qdim hp hq c :=
  verlindeAction_mul hpq hp hq a b (Primary.vac hp hq)

/-- Explicit sine-ratio formula for the quantum dimension `d_{(r, 1)}` of a first-row
Verlinde line `L_{(r, 1)}` (`1 ≤ r < q`). -/
theorem qdim_firstRow {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
    qdim hp hq (Primary.firstRow hp r hr1 hrq) =
      (-1 : ℝ) ^ (r + 1) * Real.sin (Real.pi * (p : ℝ) / q * r) /
        Real.sin (Real.pi * (p : ℝ) / q) := by
  simp only [qdim_eq_div, Primary.firstRow_def, Primary.vac_eq_mk, KacIdx.vac_r, KacIdx.vac_s,
    Primary.sMatrix_mk, modularS_def]
  have hsqrt : (2 : ℝ) * Real.sqrt (2 / ((p : ℝ) * q)) ≠ 0 := by
    have hpR : (0 : ℝ) < p := by positivity
    have hqR : (0 : ℝ) < q := by positivity
    positivity
  have hsin_p : Real.sin ((q : ℝ) * Real.pi / p) ≠ 0 := by
    have h := sin_pi_mul_coprime_ne_zero hpq.symm (by omega : 1 ≤ 1) (by omega : 1 < p)
    simpa [mul_comm] using h
  have hsin_q : Real.sin ((p : ℝ) * Real.pi / q) ≠ 0 := by
    have h := sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q)
    simpa [mul_comm] using h
  simp only [Nat.cast_one, mul_one]
  have hr1' : Real.sin (Real.pi * (p : ℝ) / q * (r : ℝ)) =
      Real.sin ((p : ℝ) * Real.pi * (r : ℝ) / q) := by ring_nf
  have hr2' : Real.sin (Real.pi * (p : ℝ) / q) = Real.sin ((p : ℝ) * Real.pi / q) := by ring_nf
  have hr3' : Real.sin (Real.pi * (q : ℝ) / p) = Real.sin ((q : ℝ) * Real.pi / p) := by ring_nf
  rw [hr1', hr2', hr3']
  field_simp [hsqrt, hsin_p, hsin_q]
  have hpow :
      (-1 : ℝ) ^ (1 + 1 + r) = (-1 : ℝ) ^ (1 + 1 + 1) * (-1 : ℝ) ^ (r + 1) := by
    rw [← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    omega
  rw [hpow]
  ring

theorem qdim_firstRow_ne_zero {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (r : ℕ) (hr1 : 1 ≤ r) (hrq : r < q) :
    qdim hp hq (Primary.firstRow hp r hr1 hrq) ≠ 0 := by
  rw [qdim_firstRow hpq hp hq r hr1 hrq]
  have h1 : (-1 : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : Real.sin (Real.pi * (p : ℝ) / q * r) ≠ 0 :=
    sin_pi_mul_coprime_ne_zero hpq hr1 hrq
  have h3 : Real.sin (Real.pi * (p : ℝ) / q) ≠ 0 := by
    simpa using sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q)
  exact div_ne_zero (mul_ne_zero h1 h2) h3

/-- Quantum dimension $d_{(2, 1)} = -2 \cos(\pi p / q)$ of $L_{(2, 1)}$ (`q ≥ 3`). -/
theorem qdim_two_one {p q : ℕ} (hpq : Nat.Coprime p q) (hp : 2 ≤ p) (hq : 3 ≤ q) :
    qdim hp (by omega) (Primary.firstRow hp 2 (by omega) hq) =
      -2 * Real.cos (Real.pi * (p : ℝ) / q) := by
  rw [qdim_firstRow hpq hp (by omega) 2 (by omega) hq]
  have hsin : Real.sin (Real.pi * (p : ℝ) / q) ≠ 0 := by
    simpa using sin_pi_mul_coprime_ne_zero hpq (by omega : 1 ≤ 1) (by omega : 1 < q)
  have hdouble :
      Real.sin (Real.pi * (p : ℝ) / q * (2 : ℕ)) =
        2 * Real.sin (Real.pi * (p : ℝ) / q) * Real.cos (Real.pi * (p : ℝ) / q) := by
    rw [Nat.cast_two, show Real.pi * (p : ℝ) / q * 2 = 2 * (Real.pi * (p : ℝ) / q) by ring,
      Real.sin_two_mul]
  rw [hdouble, show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num]
  field_simp [hsin]

end Papers.arxiv_2407_21353
