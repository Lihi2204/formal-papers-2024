module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2409_03423.CompletenessCharacterization
public import Papers.arxiv_2409_03423.Defs
public import Papers.arxiv_2409_03423.ZakTransform

/-!
# Period Section Counting and Density Bound for Multi-window Gabor Frames

Formalization of Lemma 13 and the first part of Proposition 1 from Sections 2 and 4 of Najib
Khachiaa, *"Discrete Zak Transform and Multi-window Gabor Systems on Discrete Periodic Sets"*
(`arXiv:2409.03423v1`):

- **Lemma 13** (`\label{lem4.1}`, `card_periodSection_eq_sum_card_indexSetK`,
  `card_periodSection_le_of_card_indexSetK_le`, `card_periodSection_eq_iff_card_indexSetK_eq`):
  period-section counting identity `card(𝕊_N) = ∑_{j ∈ Fin (M / q)} card(𝒦_j)` and its `qL`
  upper-bound and equality equivalences.
- **Proposition 1 (part 1)** (`\label{KRK}`, `card_periodSection_le_mul_of_isHilbertFrame`):
  if `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)`, then `card(𝕊_N) ≤ LM` (i.e. `card(𝕊_N) / M ≤ L`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_03423

/-! ### Lemma 13 (`\label{lem4.1}`): Period section cardinality identity -/

/-- Cardinality decomposition (`khachiaa.tex` Lemma 13 proof):
`card(𝕊_N) = ∑_{j ∈ Fin (M / q)} card(𝒦_j)`. -/
theorem card_periodSection_eq_sum_card_indexSetK {M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) :
    (periodSection N S).card = ∑ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card := by
  classical
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  obtain ⟨s, hs⟩ := hq_dvd_M
  have hs_eq : M / q = s := by rw [hs]; exact Nat.mul_div_cancel_left s hq
  have hs_pos : 0 < s := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hs; omega
  have hN_eq : N = s * p := by
    have : N * q = (s * p) * q := by
      calc N * q = p * M := hratio
        _ = p * (q * s) := by rw [hs]
        _ = (s * p) * q := by ring
    exact Nat.eq_of_mul_eq_mul_right hq this
  let φ : periodSection N S → Σ j : Fin (M / q), indexSetK S M p (j : ℤ) := fun m ↦
    let j0 : Fin (M / q) := ⟨m.1.1 % (M / q), Nat.mod_lt _ (hs_eq ▸ hs_pos)⟩
    let r0 : ℤ := ((m.1.1 / (M / q) : ℕ) : ℤ)
    let k0 : Fin p := (existsUnique_bezout_quot_rem hp hq hcop r0).choose.1
    ⟨j0, ⟨k0, by
      rw [mem_indexSetK_iff]
      obtain ⟨⟨k', m', r'⟩, hr0_eq, _⟩ := existsUnique_bezout_quot_rem hp hq hcop r0
      have hk_eq : k0 = k' :=
        (congrArg Prod.fst ((existsUnique_bezout_quot_rem hp hq hcop r0).choose_spec.2
          (k', m', r') hr0_eq)).symm
      dsimp only at hr0_eq
      have hm_nat : m.1.1 = j0.1 + (M / q) * (m.1.1 / (M / q)) :=
        (Nat.mod_add_div m.1.1 (M / q)).symm
      have hm_z : (m.1 : ℤ) = (j0 : ℤ) + (s : ℤ) * r0 := by
        have h1 : ((m.1.1 : ℕ) : ℤ) = ((j0.1 : ℕ) : ℤ) + ((M / q : ℕ) : ℤ) * r0 := by
          dsimp only [r0]; exact_mod_cast hm_nat
        have h2 : ((M / q : ℕ) : ℤ) = (s : ℤ) := by exact_mod_cast hs_eq
        calc (m.1 : ℤ) = ((j0.1 : ℕ) : ℤ) + ((M / q : ℕ) : ℤ) * r0 := h1
          _ = (j0 : ℤ) + (s : ℤ) * r0 := by rw [h2]
      have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
      have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
      have harg : (m.1 : ℤ) =
          ((j0 : ℤ) + (k0 : ℤ) * (M : ℤ)) + (m' * (q : ℤ) + (r' : ℤ)) * (N : ℤ) := by
        rw [hm_z, hk_eq, hr0_eq, hM_z, hN_z]; ring
      have hmS : (m.1 : ℤ) ∈ S := mem_periodSection_iff.mp m.2
      rw [harg] at hmS
      exact (hS.mem_add_int_mul_iff _ _).mp hmS⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hj_eq : a.1.1 % (M / q) = b.1.1 % (M / q) :=
        congrArg Fin.val (congrArg Sigma.fst hab)
      have hk_eq : (φ a).2.1 = (φ b).2.1 := by
        rcases hφa : φ a with ⟨j₁, k₁, hk₁⟩
        rcases hφb : φ b with ⟨j₂, k₂, hk₂⟩
        have hab' : (⟨j₁, ⟨k₁, hk₁⟩⟩ : Σ j : Fin (M / q), indexSetK S M p (j : ℤ)) =
            ⟨j₂, ⟨k₂, hk₂⟩⟩ := by rw [← hφa, ← hφb, hab]
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hab'
        exact congrArg Subtype.val (eq_of_heq h2)
      let ra : ℤ := ((a.1.1 / (M / q) : ℕ) : ℤ)
      let rb : ℤ := ((b.1.1 / (M / q) : ℕ) : ℤ)
      obtain ⟨⟨ka, ma, r'a⟩, hra_eq, _⟩ := existsUnique_bezout_quot_rem hp hq hcop ra
      obtain ⟨⟨kb, mb, r'b⟩, hrb_eq, _⟩ := existsUnique_bezout_quot_rem hp hq hcop rb
      have hka : (φ a).2.1 = ka := (congrArg Prod.fst
        ((existsUnique_bezout_quot_rem hp hq hcop ra).choose_spec.2 (ka, ma, r'a) hra_eq)).symm
      have hkb : (φ b).2.1 = kb := (congrArg Prod.fst
        ((existsUnique_bezout_quot_rem hp hq hcop rb).choose_spec.2 (kb, mb, r'b) hrb_eq)).symm
      have hkab : (ka : ℤ) = (kb : ℤ) := by
        have : ka = kb := hka.symm.trans (hk_eq.trans hkb)
        exact congrArg (fun k : Fin p ↦ (k : ℤ)) this
      dsimp only at hra_eq hrb_eq
      have hdiff_p : (p : ℤ) ∣ ra - rb := by
        refine ⟨(ma * (q : ℤ) + (r'a : ℤ)) - (mb * (q : ℤ) + (r'b : ℤ)), ?_⟩
        rw [hra_eq, hrb_eq, hkab]; ring
      obtain ⟨c, hc⟩ := hdiff_p
      have ha_lt : a.1.1 / (M / q) < p := by
        rw [Nat.div_lt_iff_lt_mul (hs_eq ▸ hs_pos), hs_eq, Nat.mul_comm, ← hN_eq]
        exact a.1.isLt
      have hb_lt : b.1.1 / (M / q) < p := by
        rw [Nat.div_lt_iff_lt_mul (hs_eq ▸ hs_pos), hs_eq, Nat.mul_comm, ← hN_eq]
        exact b.1.isLt
      have hra_ge : (0 : ℤ) ≤ ra := Nat.cast_nonneg _
      have hrb_ge : (0 : ℤ) ≤ rb := Nat.cast_nonneg _
      have hra_lt : ra < (p : ℤ) := Nat.cast_lt.mpr ha_lt
      have hrb_lt : rb < (p : ℤ) := Nat.cast_lt.mpr hb_lt
      have hc0 : c = 0 := by
        by_contra hne
        rcases lt_trichotomy c 0 with hneg | rfl | hpos
        · have : (p : ℤ) * c ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg p)
          linarith
        · exact hne rfl
        · have : (p : ℤ) * 1 ≤ (p : ℤ) * c :=
            mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg p)
          linarith
      subst hc0
      rw [mul_zero] at hc
      have hrab : a.1.1 / (M / q) = b.1.1 / (M / q) :=
        Nat.cast_injective (R := ℤ) (by linarith)
      have hab_val : a.1.1 = b.1.1 := by
        calc a.1.1 = a.1.1 % (M / q) + (M / q) * (a.1.1 / (M / q)) :=
              (Nat.mod_add_div a.1.1 (M / q)).symm
          _ = b.1.1 % (M / q) + (M / q) * (b.1.1 / (M / q)) := by rw [hj_eq, hrab]
          _ = b.1.1 := Nat.mod_add_div b.1.1 (M / q)
      exact Subtype.ext (Fin.ext hab_val)
    · rintro ⟨j, k, hk⟩
      rw [mem_indexSetK_iff] at hk
      have hM_z : (M : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hs
      have hN_z : (N : ℤ) = (s : ℤ) * (p : ℤ) := by exact_mod_cast hN_eq
      have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have hNpos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
      let x : ℤ := (j : ℤ) + (k : ℤ) * (M : ℤ)
      let n0 : ℤ := x % (N : ℤ)
      have hn0_ge : 0 ≤ n0 := Int.emod_nonneg x hN0
      have hn0_lt : n0 < (N : ℤ) := Int.emod_lt_of_pos x hNpos
      let m_fin : Fin N := ⟨n0.toNat, by omega⟩
      have hm_eq : (m_fin : ℤ) = n0 := Int.toNat_of_nonneg hn0_ge
      have hm_mem : m_fin ∈ periodSection N S := by
        rw [mem_periodSection_iff, hm_eq]
        have hdiv := Int.mul_ediv_add_emod x (N : ℤ)
        have hsub : n0 = x - (x / (N : ℤ)) * (N : ℤ) := by dsimp only [n0]; linarith
        rw [hsub]
        exact hS.sub_int_mul hk (x / (N : ℤ))
      refine ⟨⟨m_fin, hm_mem⟩, ?_⟩
      have hdiv := Int.mul_ediv_add_emod x (N : ℤ)
      have hmod_rel : (m_fin.1 : ℤ) =
          (j : ℤ) + (s : ℤ) * ((k : ℤ) * (q : ℤ) - (x / (N : ℤ)) * (p : ℤ)) := by
        rw [hm_eq]; dsimp only [n0, x] at hdiv ⊢; rw [hM_z, hN_z] at hdiv ⊢; linarith
      have hj_lt : j.1 < s := hs_eq ▸ j.isLt
      have hs0 : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
      have hmod_s : (m_fin.1 : ℤ) % (s : ℤ) = (j : ℤ) := by
        rw [hmod_rel, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hj_lt)
      have hdiv_s : (m_fin.1 : ℤ) / (s : ℤ) = (k : ℤ) * (q : ℤ) - (x / (N : ℤ)) * (p : ℤ) := by
        rw [hmod_rel, Int.add_mul_ediv_left _ _ hs0,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hj_lt), zero_add]
      have hj_eq : (φ ⟨m_fin, hm_mem⟩).1 = j := by
        ext
        have h1 : ((m_fin.1 % s : ℕ) : ℤ) = (j : ℤ) := by
          have h2 : ((m_fin.1 % s : ℕ) : ℤ) = (m_fin.1 : ℤ) % (s : ℤ) := by exact_mod_cast rfl
          rw [h2, hmod_s]
        have hnat : m_fin.1 % s = j.1 := Nat.cast_injective (R := ℤ) h1
        dsimp only [φ]
        exact (congrArg (fun d ↦ m_fin.1 % d) hs_eq).trans hnat
      have hk_eq : (φ ⟨m_fin, hm_mem⟩).2.1 = k := by
        let r0 : ℤ := ((m_fin.1 / (M / q) : ℕ) : ℤ)
        have hr0_val : r0 = (k : ℤ) * (q : ℤ) - (x / (N : ℤ)) * (p : ℤ) := by
          have h1 : r0 = (m_fin.1 : ℤ) / (s : ℤ) := by
            have hd : m_fin.1 / (M / q) = m_fin.1 / s := congrArg (fun d ↦ m_fin.1 / d) hs_eq
            dsimp only [r0]; rw [hd]; exact_mod_cast rfl
          rw [h1, hdiv_s]
        let m' : ℤ := (-(x / (N : ℤ))) / (q : ℤ)
        let r' : Fin q := ⟨((-(x / (N : ℤ))) % (q : ℤ)).toNat, by
          have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
          have hqpos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
          have h1 := Int.emod_lt_of_pos (-(x / (N : ℤ))) hqpos
          have h2 := Int.emod_nonneg (-(x / (N : ℤ))) hq0
          omega⟩
        have hr'_eq : (r' : ℤ) = (-(x / (N : ℤ))) % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)))
        have hdecomp : r0 = (k : ℤ) * (q : ℤ) + (m' * (q : ℤ) + (r' : ℤ)) * (p : ℤ) := by
          have hqdiv := Int.mul_ediv_add_emod (-(x / (N : ℤ))) (q : ℤ)
          rw [hr0_val, hr'_eq]; dsimp only [m']
          have hneg : (q : ℤ) * (-(x / (N : ℤ)) / (q : ℤ)) + -(x / (N : ℤ)) % (q : ℤ) =
              -(x / (N : ℤ)) := hqdiv
          calc (k : ℤ) * (q : ℤ) - (x / (N : ℤ)) * (p : ℤ)
              = (k : ℤ) * (q : ℤ) + (-(x / (N : ℤ))) * (p : ℤ) := by ring
            _ = (k : ℤ) * (q : ℤ) +
                ((q : ℤ) * (-(x / (N : ℤ)) / (q : ℤ)) + -(x / (N : ℤ)) % (q : ℤ)) * (p : ℤ) := by
              rw [hneg]
            _ = (k : ℤ) * (q : ℤ) +
                (-(x / (N : ℤ)) / (q : ℤ) * (q : ℤ) + -(x / (N : ℤ)) % (q : ℤ)) * (p : ℤ) := by ring
        have huniq := (existsUnique_bezout_quot_rem hp hq hcop r0).choose_spec.2
          (k, m', r') hdecomp
        exact (congrArg Prod.fst huniq).symm
      rcases hσ : φ ⟨m_fin, hm_mem⟩ with ⟨j', k', hk'⟩
      have hj'' : j' = j := by rw [← hj_eq, hσ]
      subst hj''
      have hk'' : k' = k := by rw [← hk_eq, hσ]
      subst hk''
      rfl
  simpa only [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_of_bijective hbij

/-- **Lemma 13 (part 1)** (`khachiaa.tex` Lemma 13 / `\label{lem4.1}`):
If `card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)`, then `card(𝕊_N) ≤ LM`. -/
theorem card_periodSection_le_of_card_indexSetK_le {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S)
    (hle : ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) :
    (periodSection N S).card ≤ L * M := by
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  rw [card_periodSection_eq_sum_card_indexSetK hM hN hp hq hcop hratio hS]
  calc ∑ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card
      ≤ ∑ _ : Fin (M / q), q * L := Finset.sum_le_sum fun j _ ↦ hle j
    _ = (M / q) * (q * L) := by simp
    _ = L * ((M / q) * q) := by ring
    _ = L * M := by rw [Nat.div_mul_cancel hq_dvd_M]

/-- **Lemma 13 (part 2)** (`khachiaa.tex` Lemma 13 / `\label{lem4.1}`):
Assuming `card(𝒦_j) ≤ qL` for all `j ∈ Fin (M / q)`, we have `card(𝒦_j) = qL` for all
`j ∈ Fin (M / q)` if and only if `card(𝕊_N) = LM`. -/
theorem card_periodSection_eq_iff_card_indexSetK_eq {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S)
    (hle : ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L) :
    (∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L) ↔
      (periodSection N S).card = L * M := by
  have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
  have hLM : (M / q) * (q * L) = L * M := by
    calc (M / q) * (q * L) = L * ((M / q) * q) := by ring
      _ = L * M := by rw [Nat.div_mul_cancel hq_dvd_M]
  rw [card_periodSection_eq_sum_card_indexSetK hM hN hp hq hcop hratio hS, ← hLM]
  have hsum_const : (M / q) * (q * L) = ∑ _ : Fin (M / q), q * L := by simp
  rw [hsum_const, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)]
  simp

/-! ### Proposition 1 (part 1, `\label{KRK}`): Density bound for multi-window Gabor frames -/

/-- **Proposition 1 (part 1)** (`khachiaa.tex` Proposition 1 / `\label{KRK}`):
If `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)`, then `card(𝕊_N) / M ≤ L`, i.e., `card(𝕊_N) ≤ LM`. -/
theorem card_periodSection_le_mul_of_isHilbertFrame {L M N p q : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B) :
    (periodSection N S).card ≤ L * M := by
  refine card_periodSection_le_of_card_indexSetK_le hM hN hp hq hcop hratio hS fun j ↦ ?_
  have hae := ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp
    (InnerProductSpace.isCompleteFamily_iff.mpr hf.dense_span_range)).1 j
  have hne_ae : ¬ (∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), False) := by
    intro hfalse
    have h0 : ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) {θ : ℝ | ¬ False} = 0 :=
      ae_iff.mp hfalse
    simp [MeasureTheory.Measure.restrict_apply' measurableSet_Ico] at h0
  have hex : ∃ θ : ℝ,
      (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j : ℤ) θ).rank =
        (indexSetK S M p (j : ℤ)).card := by
    by_contra hno
    push Not at hno
    exact hne_ae (hae.mono fun θ hθ ↦ hno θ hθ)
  obtain ⟨θ, hrank⟩ := hex
  rw [← hrank]
  have hle := Matrix.rank_le_card_height
    (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j : ℤ) θ)
  simpa [Fintype.card_prod, mul_comm] using hle

end Papers.arxiv_2409_03423
