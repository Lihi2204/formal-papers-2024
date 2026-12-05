module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.Structural

/-!
# Section 3 (Part 1): Block-Periodic Sequence Constructions for GPSEDFs, PSEDFs, and MGPSEDFs

This file formalizes the block-periodic sequence constructions in Section 3
(`main.tex:371-473, 605-621`) of Huczynska and Hume (`arXiv:2403.16284`):

- **Block-periodic GPSEDFs (`\label{GPSEDFblock}`, `main.tex:389-433`)**:
  `gpsedfBlockSeq`, `gpsedfBlockSet`, `thm_gpsedf_block`, `cor_gpsedf_block_param_friendly`.
- **General PSEDFs and specializations (`\label{generalPSEDF}`, `main.tex:375-380, 438-473`)**:
  `thm_general_psedf`, `thm_hucNg_i`, `thm_hucNg_ii`, `cor_general_psedf_param_friendly_i`,
  `cor_general_psedf_param_friendly_ii`, `cor_powers_i`, `cor_powers_ii`.
- **Multiset block MGPSEDFs (`main.tex:606-620`)**:
  `mgpsedfBlockSeq`, `mgpsedfBlockMultiset`, `mgpsedfBlockMultiset_isNonDisjointMGPSEDF`,
  `thm_mgpsedf_block`.
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

private lemma ite_one_zero_eq_one (P : Prop) [Decidable P] :
    ((if P then (1 : ℕ) else 0) = 1) ↔ P := by
  split_ifs with h <;> simp [h]

private lemma sum_zmod_eq_sum_range (v : ℕ) [NeZero v] (f : ZMod v → ℕ) :
    ∑ t : ZMod v, f t = ∑ t ∈ Finset.range v, f (t : ZMod v) := by
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ f (t : ZMod v)) v]
  let e : Fin v ≃ ZMod v :=
    ⟨fun t ↦ (t.1 : ZMod v), fun z ↦ ⟨z.val, ZMod.val_lt z⟩,
      fun t ↦ Fin.ext (by simp [Nat.mod_eq_of_lt t.2]), fun z ↦ by simp⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma sum_range_mul (m p : ℕ) (w : ℕ → ℕ) :
    ∑ t ∈ Finset.range (m * p), w t =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range p, w (q * p + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_mod_eq_mul {M p : ℕ} (hpM : p ∣ M) (u : ℕ → ℕ) :
    ∑ t ∈ Finset.range M, u (t % p) = (M / p) * ∑ r ∈ Finset.range p, u r := by
  conv_lhs => rw [← Nat.div_mul_cancel hpM, sum_range_mul]
  have hterm : ∀ q ∈ Finset.range (M / p),
      ∑ r ∈ Finset.range p, u ((q * p + r) % p) = ∑ r ∈ Finset.range p, u r :=
    fun q _ ↦ Finset.sum_congr rfl fun r hr ↦ by rw [Nat.mul_add_mod_of_lt (Finset.mem_range.mp hr)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma sum_range_add_mod {p : ℕ} (hp : 0 < p) (δ : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ Finset.range p, g ((r + δ) % p) = ∑ r ∈ Finset.range p, g r := by
  have : NeZero p := ⟨hp.ne'⟩
  let π : Fin p → Fin p := fun r ↦ ⟨(r.1 + δ) % p, Nat.mod_lt _ hp⟩
  have hπ_inj : Function.Injective π := fun r₁ r₂ heq ↦ by
    have hcast : (((r₁.1 + δ) % p : ℕ) : ZMod p) = (((r₂.1 + δ) % p : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) (congrArg Fin.val heq)
    have hz : (r₁.1 : ZMod p) + (δ : ZMod p) = (r₂.1 : ZMod p) + (δ : ZMod p) := by
      simpa [Nat.cast_add] using hcast
    have hv := congrArg ZMod.val (add_right_cancel hz)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hv
    exact Fin.ext hv
  have hπ_bij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, rfl⟩
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ g ((r + δ) % p)) p, ← Fin.sum_univ_eq_sum_range g p]
  exact Equiv.sum_comp (Equiv.ofBijective π hπ_bij) fun r ↦ g r.1

private lemma sum_range_ite_lt_mul {P L : ℕ} (hLP : L ≤ P) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.range P, (if r < L then 1 else 0) * f r = ∑ r ∈ Finset.range L, f r := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hLP
  have h1 : ∑ r ∈ Finset.range L, (if r < L then 1 else 0) * f r =
      ∑ r ∈ Finset.range L, f r :=
    Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  have h2 : ∑ k ∈ Finset.range c, (if L + k < L then 1 else 0) * f (L + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [show ¬(L + k < L) by omega]
  rw [Finset.sum_range_add, h1, h2, add_zero]

private lemma sum_range_ite_lt_fin {k b : ℕ} (hk : k ≤ b) (l : Fin k → ℕ) :
    ∑ q ∈ Finset.range b, (if hq : q < k then l ⟨q, hq⟩ else 0) = ∑ s : Fin k, l s := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ∑ q ∈ Finset.range k, (if hq : q < k then l ⟨q, hq⟩ else 0) =
      ∑ s : Fin k, l s := by
    rw [← Fin.sum_univ_eq_sum_range (fun q ↦ if hq : q < k then l ⟨q, hq⟩ else 0) k]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [s.2]
  have h2 : ∑ d ∈ Finset.range c, (if hq : k + d < k then l ⟨k + d, hq⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by simp [show ¬(k + d < k) by omega]
  rw [Finset.sum_range_add, h1, h2, add_zero]

private lemma zmod_val_natCast_mod_of_dvd {a₀ p : ℕ} (hp : p ∣ a₀) (n : ℕ) :
    ((n : ZMod a₀).val) % p = n % p := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hp]

private lemma add_mod_of_dvd {n p q δ : ℕ} (hqp : q ∣ p) :
    (n % p + δ) % q = (n + δ) % q := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd n hqp, ← Nat.add_mod]

private lemma block_chain_dvd {m : ℕ} (a : Fin (m + 1) → ℕ) (b : Fin m → ℕ)
    (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ) :
    ∀ ⦃r s : Fin (m + 1)⦄, r ≤ s → a s ∣ a r := by
  have hstep : ∀ d k : ℕ, ∀ hk : k + d ≤ m,
      a ⟨k + d, Nat.lt_succ_of_le hk⟩ ∣ a ⟨k, by omega⟩ := by
    intro d; induction d with
    | zero => intro k hk; simp
    | succ d ih =>
      intro k hk
      let i : Fin m := ⟨k + d, by omega⟩
      have hdvd : a ⟨k + (d + 1), Nat.lt_succ_of_le hk⟩ ∣ a ⟨k + d, by omega⟩ :=
        ⟨b i, by
          rw [show (⟨k + d, by omega⟩ : Fin (m + 1)) = i.castSucc from rfl,
            show (⟨k + (d + 1), Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = i.succ from
              Fin.ext (by simp [i]; omega), (hb i).2, mul_comm]⟩
      exact dvd_trans hdvd (ih k (by omega))
  intro r s hrs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hrs : r.1 ≤ s.1)
  have hk : r.1 + d ≤ m := by have := Nat.le_of_lt_succ s.2; omega
  have h := hstep d r.1 hk
  rwa [show (⟨r.1 + d, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = s from Fin.ext hd.symm,
    show (⟨r.1, by omega⟩ : Fin (m + 1)) = r from rfl] at h

private lemma block_lambda_entry_eq {a₀ sz_i sz_j L_i L_j P_i P_j : ℕ} (ha₀ : 0 < a₀)
    (hPi_pos : 0 < P_i) (hPj_pos : 0 < P_j) (hPi : P_i ∣ a₀) (hPj : P_j ∣ a₀)
    (hsz_i : sz_i = L_i * (a₀ / P_i)) (hsz_j : sz_j = L_j * (a₀ / P_j))
    (hdvd : a₀ ∣ sz_i * sz_j) :
    (sz_i * sz_j) / a₀ = (a₀ * L_i * L_j) / (P_i * P_j) := by
  let u := (sz_i * sz_j) / a₀
  have hki : sz_i * P_i = L_i * a₀ := by rw [hsz_i, mul_assoc, Nat.div_mul_cancel hPi]
  have hkj : sz_j * P_j = L_j * a₀ := by rw [hsz_j, mul_assoc, Nat.div_mul_cancel hPj]
  have hprod : a₀ * (u * (P_i * P_j)) = a₀ * (a₀ * L_i * L_j) := by
    calc a₀ * (u * (P_i * P_j)) = (a₀ * u) * (P_i * P_j) := by ring
      _ = (sz_i * sz_j) * (P_i * P_j) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (sz_i * P_i) * (sz_j * P_j) := by ring
      _ = (L_i * a₀) * (L_j * a₀) := by rw [hki, hkj]
      _ = a₀ * (a₀ * L_i * L_j) := by ring
  rw [← Nat.mul_left_cancel ha₀ hprod, Nat.mul_div_left u (Nat.mul_pos hPi_pos hPj_pos)]

private lemma exists_nondisjoint_psedf_eq {v₁ v₂ m k lam : ℕ} [NeZero v₁] [NeZero v₂]
    (hv : v₁ = v₂) (h : ∃ F : Fin m → Finset (ZMod v₁), IsNonDisjointPSEDF v₁ m k lam F) :
    ∃ F : Fin m → Finset (ZMod v₂), IsNonDisjointPSEDF v₂ m k lam F := by
  subst hv; simpa using h

end PrivateHelpers

public section

/-! ### Block-Periodic GPSEDF Construction (`\label{GPSEDFblock}`, `main.tex:389-433`) -/

section BlockGPSEDF

/-- Block-periodic binary indicator sequence `X_i` on `ZMod a₀` (`\label{GPSEDFblock}`,
`main.tex:399-403`): entry `t` is `1` if `t.val % a_prev < η * a_curr`, and `0` otherwise. -/
def gpsedfBlockSeq (a₀ a_prev a_curr η : ℕ) : ZMod a₀ → ℕ :=
  fun t ↦ if t.val % a_prev < η * a_curr then 1 else 0

theorem gpsedfBlockSeq_def (a₀ a_prev a_curr η : ℕ) :
    gpsedfBlockSeq a₀ a_prev a_curr η =
      fun t ↦ if t.val % a_prev < η * a_curr then 1 else 0 := by
  rfl

@[simp]
theorem gpsedfBlockSeq_apply (a₀ a_prev a_curr η : ℕ) (t : ZMod a₀) :
    gpsedfBlockSeq a₀ a_prev a_curr η t = if t.val % a_prev < η * a_curr then 1 else 0 := by
  rfl

/-- `gpsedfBlockSeq` is a binary `{0, 1}`-valued sequence. -/
theorem isBinarySeq_gpsedfBlockSeq (a₀ a_prev a_curr η : ℕ) :
    IsBinarySeq (gpsedfBlockSeq a₀ a_prev a_curr η) := by
  rw [isBinarySeq_iff]
  intro t; rw [gpsedfBlockSeq_apply]; split_ifs <;> simp

/-- Subset of `ZMod a₀` corresponding to `gpsedfBlockSeq a₀ a_prev a_curr η`. -/
def gpsedfBlockSet (a₀ a_prev a_curr η : ℕ) [NeZero a₀] : Finset (ZMod a₀) :=
  finsetOfSeq (gpsedfBlockSeq a₀ a_prev a_curr η)

theorem gpsedfBlockSet_def (a₀ a_prev a_curr η : ℕ) [NeZero a₀] :
    gpsedfBlockSet a₀ a_prev a_curr η = finsetOfSeq (gpsedfBlockSeq a₀ a_prev a_curr η) := by
  rfl

@[simp]
theorem mem_gpsedfBlockSet {a₀ a_prev a_curr η : ℕ} [NeZero a₀] {t : ZMod a₀} :
    t ∈ gpsedfBlockSet a₀ a_prev a_curr η ↔ t.val % a_prev < η * a_curr := by
  rw [gpsedfBlockSet_def, mem_finsetOfSeq, gpsedfBlockSeq_apply, ite_one_zero_eq_one]

private lemma card_gpsedfBlockSet {a₀ a_prev a_curr η b : ℕ} [NeZero a₀]
    (hprev : a_prev = b * a_curr) (hdvd : a_prev ∣ a₀) (hη : η ≤ b - 1) (hb : 2 ≤ b) :
    #(gpsedfBlockSet a₀ a_prev a_curr η) = η * a_curr * (a₀ / a_prev) := by
  have hL : η * a_curr ≤ a_prev := by rw [hprev]; exact Nat.mul_le_mul_right a_curr (by omega)
  rw [gpsedfBlockSet_def, card_finsetOfSeq (isBinarySeq_gpsedfBlockSeq a₀ a_prev a_curr η),
    seqWeight_def, sum_zmod_eq_sum_range]
  simp_rw [gpsedfBlockSeq_apply, zmod_val_natCast_mod_of_dvd hdvd]
  rw [sum_range_mod_eq_mul hdvd (fun r ↦ if r < η * a_curr then 1 else 0),
    show ∑ r ∈ Finset.range a_prev, (if r < η * a_curr then 1 else 0) = η * a_curr by
      simpa using sum_range_ite_lt_mul hL (fun _ ↦ 1), mul_comm]

private lemma crossCorr_gpsedfBlockSeq {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b : Fin m → ℕ) (η : Fin m → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hη : ∀ i : Fin m, 1 ≤ η i ∧ η i ≤ b i - 1)
    {i j : Fin m} (hij : i < j) (δ : ZMod (a 0)) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    seqCrossCorr (gpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (η i))
      (gpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (η j)) δ =
      (a 0 / a i.castSucc) * ((η i * a i.succ / a j.castSucc) * (η j * a j.succ)) := by
  intro _
  set P := a i.castSucc; set L := η i * a i.succ
  set Q := a j.castSucc; set M := η j * a j.succ
  have hP_dvd : P ∣ a 0 := block_chain_dvd a b hb (Fin.zero_le i.castSucc)
  have hQ_dvd : Q ∣ a 0 := block_chain_dvd a b hb (Fin.zero_le j.castSucc)
  have hQ_dvd_P : Q ∣ P := block_chain_dvd a b hb (le_of_lt hij)
  have hQ_dvd_L : Q ∣ L := dvd_mul_of_dvd_right (block_chain_dvd a b hb hij) (η i)
  have hLP : L ≤ P := by
    have h1 : η i ≤ b i := by have := (hη i).2; have := (hb i).1; omega
    exact (Nat.mul_le_mul_right _ h1).trans_eq (hb i).2.symm
  have hMQ : M ≤ Q := by
    have h1 : η j ≤ b j := by have := (hη j).2; have := (hb j).1; omega
    exact (Nat.mul_le_mul_right _ h1).trans_eq (hb j).2.symm
  rw [← ZMod.natCast_zmod_val δ, seqCrossCorr_eq_sum_range]
  have hterm : ∀ t : ℕ,
      gpsedfBlockSeq (a 0) P (a i.succ) (η i) (t : ZMod (a 0)) *
        gpsedfBlockSeq (a 0) Q (a j.succ) (η j) (((t + δ.val : ℕ) : ZMod (a 0))) =
      (if t % P < L then 1 else 0) * (if (t % P + δ.val) % Q < M then 1 else 0) := fun t ↦ by
    rw [gpsedfBlockSeq_apply, gpsedfBlockSeq_apply, zmod_val_natCast_mod_of_dvd hP_dvd t,
      zmod_val_natCast_mod_of_dvd hQ_dvd (t + δ.val), add_mod_of_dvd hQ_dvd_P]
  simp_rw [hterm]
  rw [sum_range_mod_eq_mul hP_dvd
      (fun r ↦ (if r < L then 1 else 0) * (if (r + δ.val) % Q < M then 1 else 0)),
    sum_range_ite_lt_mul hLP (fun r ↦ if (r + δ.val) % Q < M then 1 else 0)]
  have hmodQ : ∀ r : ℕ, (if (r + δ.val) % Q < M then 1 else 0) =
      if (r % Q + δ.val) % Q < M then 1 else 0 := fun r ↦ by rw [add_mod_of_dvd (dvd_refl Q)]
  rw [Finset.sum_congr rfl fun r _ ↦ hmodQ r]
  rw [sum_range_mod_eq_mul hQ_dvd_L (fun s ↦ if (s + δ.val) % Q < M then 1 else 0),
    sum_range_add_mod (ha j.castSucc) δ.val (fun s ↦ if s < M then 1 else 0),
    show ∑ s ∈ Finset.range Q, (if s < M then 1 else 0) = M by
      simpa using sum_range_ite_lt_mul hMQ (fun _ ↦ 1)]

/-- Explicit block-periodic non-disjoint GPSEDF witness (`\label{GPSEDFblock}`,
`main.tex:389-421`, generalized to all `m : ℕ`). -/
theorem gpsedfBlockSet_isNonDisjointGPSEDF {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b : Fin m → ℕ) (η : Fin m → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hη : ∀ i : Fin m, 1 ≤ η i ∧ η i ≤ b i - 1) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    let k : Fin m → ℕ := fun i ↦ η i * a i.succ * (a 0 / a i.castSucc)
    let A : Fin m → Finset (ZMod (a 0)) :=
      fun i ↦ gpsedfBlockSet (a 0) (a i.castSucc) (a i.succ) (η i)
    IsNonDisjointGPSEDF (a 0) m k A ∧
      Finset.gpsedfLambdaMatrix (a 0) k = Matrix.of fun i j ↦
        if i = j then 0
        else (a 0 * (η i * a i.succ) * (η j * a j.succ)) / (a i.castSucc * a j.castSucc) := by
  intro _ k A
  have hgp : IsNonDisjointGPSEDF (a 0) m k A := by
    refine IsNonDisjointGPSEDF.of_const (ZMod.card (a 0)) (Fintype.card_fin m) ?_ ?_
    · exact fun i ↦ card_gpsedfBlockSet (hb i).2
        (block_chain_dvd a b hb (Fin.zero_le i.castSucc)) (hη i).2 (hb i).1
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(a 0 / a i.castSucc) * ((η i * a i.succ / a j.castSucc) * (η j * a j.succ)),
          fun δ ↦ ?_⟩
        rw [← neg_neg δ, Finset.addDiffCount_neg_comm]
        have hbin := (thm_bin_seq_sets
          (isBinarySeq_gpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (η i))
          (isBinarySeq_gpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (η j))).1 (-δ)
        rw [← gpsedfBlockSet_def, ← gpsedfBlockSet_def] at hbin
        exact hbin ▸ crossCorr_gpsedfBlockSeq a b η ha hb hη hlt (-δ)
      · refine ⟨(a 0 / a j.castSucc) * ((η j * a j.succ / a i.castSucc) * (η i * a i.succ)),
          fun δ ↦ ?_⟩
        have hbin := (thm_bin_seq_sets
          (isBinarySeq_gpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (η j))
          (isBinarySeq_gpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (η i))).1 δ
        rw [← gpsedfBlockSet_def, ← gpsedfBlockSet_def] at hbin
        exact hbin ▸ crossCorr_gpsedfBlockSeq a b η ha hb hη hgt δ
  refine ⟨hgp, ?_⟩
  ext i j
  rw [Finset.gpsedfLambdaMatrix_apply, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact block_lambda_entry_eq (ha 0) (ha i.castSucc) (ha j.castSucc)
      (block_chain_dvd a b hb (Fin.zero_le i.castSucc))
      (block_chain_dvd a b hb (Fin.zero_le j.castSucc)) rfl rfl
      (hgp.isNonDisjointMGPSEDF.dvd_mul hij)

/-- Theorem (`\label{GPSEDFblock}`, `main.tex:389-421`, generalized to all `m : ℕ`): given
positive divisors `a : Fin (m + 1) → ℕ` with `a i.castSucc = b i * a i.succ` (`2 ≤ b i`) and
`1 ≤ η i ≤ b i - 1`, there exists a non-disjoint
`(a 0, m; η i * a i.succ * (a 0 / a i.castSucc))`-GPSEDF in `ZMod (a 0)` with explicit
`λ`-matrix. -/
theorem thm_gpsedf_block {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b : Fin m → ℕ) (η : Fin m → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hη : ∀ i : Fin m, 1 ≤ η i ∧ η i ≤ b i - 1) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    let k : Fin m → ℕ := fun i ↦ η i * a i.succ * (a 0 / a i.castSucc)
    (∃ A : Fin m → Finset (ZMod (a 0)), IsNonDisjointGPSEDF (a 0) m k A) ∧
      Finset.gpsedfLambdaMatrix (a 0) k = Matrix.of fun i j ↦
        if i = j then 0
        else (a 0 * (η i * a i.succ) * (η j * a j.succ)) / (a i.castSucc * a j.castSucc) :=
  let h := gpsedfBlockSet_isNonDisjointGPSEDF a b η ha hb hη
  ⟨⟨_, h.1⟩, h.2⟩

/-- Corollary (`\label{GPSEDFblockparameterfriendly}`, `main.tex:425-433`, generalized to all
`m : ℕ`): parameter-friendly form of `thm_gpsedf_block` in `ZMod (∏ j, c j)`. -/
theorem cor_gpsedf_block_param_friendly {m : ℕ}
    (c : Fin (m + 1) → ℕ) (d : Fin m → ℕ)
    (hc_front : ∀ i : Fin m, 2 ≤ c i.castSucc) (hc_last : 1 ≤ c (Fin.last m))
    (hd : ∀ i : Fin m, 1 ≤ d i ∧ d i ≤ c i.castSucc - 1) :
    let v := ∏ j : Fin (m + 1), c j
    let _ : NeZero v := ⟨(Finset.prod_pos fun j _ ↦ by
      rcases eq_or_ne j (Fin.last m) with rfl | hne
      · exact hc_last
      · have hj : j.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h ↦ hne (Fin.ext h))
        have h := hc_front ⟨j.1, hj⟩
        have hcast : (⟨j.1, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
        rw [hcast] at h; omega).ne'⟩
    ∃ A : Fin m → Finset (ZMod v),
      IsNonDisjointGPSEDF v m (fun i ↦ d i * (v / c i.castSucc)) A := by
  intro v _
  have hc_pos : ∀ j : Fin (m + 1), 0 < c j := fun j ↦ by
    rcases eq_or_ne j (Fin.last m) with rfl | hne
    · exact hc_last
    · have hj : j.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h ↦ hne (Fin.ext h))
      have h := hc_front ⟨j.1, hj⟩
      have hcast : (⟨j.1, hj⟩ : Fin m).castSucc = j := Fin.ext rfl
      rw [hcast] at h; omega
  let a : Fin (m + 1) → ℕ := fun j ↦ if j = 0 then v else ∏ s ∈ Finset.Ici j, c s
  have ha_val : ∀ j : Fin (m + 1), a j = ∏ s ∈ Finset.Ici j, c s := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      have h0 : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by ext s; simp
      simp [a, v, h0]
    · simp [a, hj]
  have hb : ∀ i : Fin m, 2 ≤ c i.castSucc ∧ a i.castSucc = c i.castSucc * a i.succ := fun i ↦ by
    refine ⟨hc_front i, ?_⟩
    have hIci : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
      ext s
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      omega
    have hnot : i.castSucc ∉ Finset.Ici i.succ := by
      simp [Finset.mem_Ici, Fin.le_iff_val_le_val]
    rw [ha_val, ha_val, hIci, Finset.prod_insert hnot]
  obtain ⟨A, hA⟩ := (thm_gpsedf_block a (fun i ↦ c i.castSucc) d
    (fun j ↦ ha_val j ▸ Finset.prod_pos fun s _ ↦ hc_pos s) hb hd).1
  have hk_eq : (fun i : Fin m ↦ d i * a i.succ * (a 0 / a i.castSucc)) =
      fun i : Fin m ↦ d i * (v / c i.castSucc) := by
    ext i
    have ha0 : a 0 = v := rfl
    have hdvd_a : a i.castSucc ∣ v :=
      ha0 ▸ block_chain_dvd a (fun i ↦ c i.castSucc) hb (Fin.zero_le i.castSucc)
    have hdiv_eq : v / c i.castSucc = a i.succ * (v / a i.castSucc) := by
      apply Nat.eq_of_mul_eq_mul_left (hc_pos i.castSucc)
      calc c i.castSucc * (v / c i.castSucc) = v :=
            Nat.mul_div_cancel' (Finset.dvd_prod_of_mem c (Finset.mem_univ _))
        _ = a i.castSucc * (v / a i.castSucc) := (Nat.mul_div_cancel' hdvd_a).symm
        _ = c i.castSucc * (a i.succ * (v / a i.castSucc)) := by rw [(hb i).2, mul_assoc]
    rw [ha0, hdiv_eq, mul_assoc]
  exact ⟨A, by rwa [hk_eq] at hA⟩

end BlockGPSEDF

/-! ### General Non-Disjoint PSEDFs and Power Corollaries (`main.tex:375-380, 438-473`) -/

section GeneralPSEDF

/-- Theorem (`\label{generalPSEDF}`, `main.tex:438-440`): if `d i / c i.castSucc = z ∈ (0, 1)` for
all `i : Fin m` (`m ≥ 2`), then there exists a non-disjoint `(v, m, v * z, v * z^2)`-PSEDF in
`ZMod v` where `v = ∏ j, c j`. -/
theorem thm_general_psedf {m : ℕ} (hm : 2 ≤ m)
    (d : Fin m → ℕ) (c : Fin (m + 1) → ℕ) (hc : ∀ j : Fin (m + 1), 1 ≤ c j)
    {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1)
    (hfrac : ∀ i : Fin m, (d i : ℚ) / (c i.castSucc : ℚ) = z) :
    let v := ∏ j : Fin (m + 1), c j
    let _ : NeZero v := ⟨(Finset.prod_pos fun j _ ↦ hc j).ne'⟩
    ∃ k lam : ℕ, (k : ℚ) = (v : ℚ) * z ∧ (lam : ℚ) = (v : ℚ) * z ^ 2 ∧
      ∃ F : Fin m → Finset (ZMod v), IsNonDisjointPSEDF v m k lam F := by
  intro _ _; set v := ∏ j : Fin (m + 1), c j
  have hd_pos : ∀ i : Fin m, 1 ≤ d i := fun i ↦ by
    have hci : (0 : ℚ) < (c i.castSucc : ℚ) := Nat.cast_pos.mpr (hc i.castSucc)
    have h1 : (d i : ℚ) = z * (c i.castSucc : ℚ) := (div_eq_iff hci.ne').mp (hfrac i)
    exact Nat.cast_pos.mp (h1 ▸ mul_pos hz0 hci)
  have hd_lt : ∀ i : Fin m, d i < c i.castSucc := fun i ↦ by
    have hci : (0 : ℚ) < (c i.castSucc : ℚ) := Nat.cast_pos.mpr (hc i.castSucc)
    have h1 : (d i : ℚ) = z * (c i.castSucc : ℚ) := (div_eq_iff hci.ne').mp (hfrac i)
    exact Nat.cast_lt.mp (h1 ▸ mul_lt_of_lt_one_left hci hz1)
  obtain ⟨F, hF⟩ := cor_gpsedf_block_param_friendly c d
    (fun i ↦ by have := hd_pos i; have := hd_lt i; omega) (hc (Fin.last m))
    (fun i ↦ ⟨hd_pos i, by have := hd_lt i; omega⟩)
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ hc j).ne'
  have hk_rat : ∀ i : Fin m, ((d i * (v / c i.castSucc) : ℕ) : ℚ) = (v : ℚ) * z := fun i ↦ by
    have hc_dvd : c i.castSucc ∣ v := Finset.dvd_prod_of_mem c (Finset.mem_univ i.castSucc)
    have hc_ne : (c i.castSucc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc i.castSucc))
    rw [Nat.cast_mul, Nat.cast_div hc_dvd hc_ne, ← hfrac i]; field_simp
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  let k := d i0 * (v / c i0.castSucc)
  have hk_const : (fun i : Fin m ↦ d i * (v / c i.castSucc)) = fun _ ↦ k := by
    ext i; exact Nat.cast_inj.mp (by rw [hk_rat i, hk_rat i0])
  rw [hk_const] at hF
  have hdvd : v ∣ k * k :=
    hF.isNonDisjointMGPSEDF.dvd_mul (show i0 ≠ i1 by simp [Fin.ext_iff, i0, i1])
  let lam := (k * k) / v
  have hlam_rat : (lam : ℚ) = (v : ℚ) * z ^ 2 := by
    dsimp [lam]; rw [Nat.cast_div hdvd hv_ne, Nat.cast_mul, hk_rat i0]; field_simp
  have hpsedf : IsNonDisjointPSEDF v m k lam F := by
    rw [isNonDisjointGPSEDF_iff] at hF; rw [isNonDisjointPSEDF_iff]
    exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
  exact ⟨k, lam, hk_rat i0, hlam_rat, F, hpsedf⟩

/-- Theorem (`\label{HucNgpaper}` (i), `main.tex:375-377, 444`): for any `1 ≤ a`, `1 ≤ r`, there
exists a non-disjoint `(r * a^2, 2, r * a, r)`-PSEDF and hence SEDF in `ZMod (r * a^2)`. -/
theorem thm_hucNg_i {a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r) :
    let _ : NeZero (r * a ^ 2) := ⟨(Nat.mul_pos hr (pow_pos ha 2)).ne'⟩
    ∃ F : Fin 2 → Finset (ZMod (r * a ^ 2)),
      IsNonDisjointPSEDF (r * a ^ 2) 2 (r * a) r F ∧
        IsNonDisjointSEDF (r * a ^ 2) 2 (r * a) r F := by
  intro _
  rcases eq_or_lt_of_le ha with rfl | ha2
  · let F : Fin 2 → Finset (ZMod (r * 1 ^ 2)) := fun _ ↦ Finset.univ
    have hpsedf : IsNonDisjointPSEDF (r * 1 ^ 2) 2 (r * 1) r F := by
      rw [isNonDisjointPSEDF_iff, ZMod.card, Fintype.card_fin]
      refine ⟨rfl, rfl, fun i ↦ by simp [F], fun i j _ g ↦ ?_⟩
      simp only [F, Finset.addDiffCount_eq_card_filter_sub, Finset.univ_product_univ]
      have hbij : #(((Finset.univ : Finset (ZMod (r * 1 ^ 2) × ZMod (r * 1 ^ 2))).filter
          fun p ↦ p.1 - p.2 = g)) = #(Finset.univ : Finset (ZMod (r * 1 ^ 2))) := by
        refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ h₁ p₂ h₂ heq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact Prod.ext (by linear_combination h₁ - h₂ + heq) heq)
          (fun y _ ↦ ⟨(g + y, y), by simp, rfl⟩)
      rw [hbij, Finset.card_univ, ZMod.card]; ring
    exact ⟨F, hpsedf, by simpa using hpsedf.isNonDisjointSEDF⟩
  · let c : Fin 3 → ℕ := ![a, a, r]; let d : Fin 2 → ℕ := ![1, 1]; let z : ℚ := 1 / (a : ℚ)
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
    have hv : ∏ j : Fin 3, c j = r * a ^ 2 := by simp [Fin.prod_univ_three, c]; ring
    have : NeZero (∏ j : Fin 3, c j) := ⟨by rw [hv]; exact (Nat.mul_pos hr (pow_pos ha 2)).ne'⟩
    obtain ⟨k, lam, hk, hlam, F, hF⟩ := thm_general_psedf (le_refl 2) d c
      (fun j ↦ by fin_cases j <;> simp [c, ha, hr])
      (one_div_pos.mpr ha_pos) ((div_lt_one ha_pos).mpr (by exact_mod_cast ha2))
      (fun i ↦ by fin_cases i <;> simp [c, d])
    have hk_eq : k = r * a := Nat.cast_inj.mp (by rw [hk, hv]; push_cast [z]; field_simp)
    have hlam_eq : lam = r := Nat.cast_inj.mp (by rw [hlam, hv]; push_cast [z]; field_simp)
    rw [hk_eq, hlam_eq] at hF
    obtain ⟨F', hF'⟩ := exists_nondisjoint_psedf_eq hv ⟨F, hF⟩
    exact ⟨F', hF', by simpa using hF'.isNonDisjointSEDF⟩

/-- Theorem (`\label{HucNgpaper}` (ii), `main.tex:375-378, 444`): for `1 < N`, there exists a
non-disjoint `(2^N, N, 2^(N-1), 2^(N-2))`-PSEDF and hence
`(2^N, N, 2^(N-1), (N-1) * 2^(N-2))`-SEDF in `ZMod (2^N)`. -/
theorem thm_hucNg_ii {N : ℕ} (hN : 1 < N) :
    let _ : NeZero (2 ^ N) := ⟨(pow_pos (by decide : 0 < 2) N).ne'⟩
    ∃ F : Fin N → Finset (ZMod (2 ^ N)),
      IsNonDisjointPSEDF (2 ^ N) N (2 ^ (N - 1)) (2 ^ (N - 2)) F ∧
        IsNonDisjointSEDF (2 ^ N) N (2 ^ (N - 1)) ((N - 1) * 2 ^ (N - 2)) F := by
  intro _
  let c : Fin (N + 1) → ℕ := fun j ↦ if j.1 < N then 2 else 1
  let d : Fin N → ℕ := fun _ ↦ 1
  have hv : ∏ j : Fin (N + 1), c j = 2 ^ N := by
    rw [Fin.prod_univ_castSucc]; simp [c]
  have : NeZero (∏ j : Fin (N + 1), c j) := ⟨by rw [hv]; exact (pow_pos (by decide) N).ne'⟩
  obtain ⟨k, lam, hk, hlam, F, hF⟩ := thm_general_psedf hN d c
    (fun j ↦ by dsimp [c]; split_ifs <;> omega) (z := (1 / 2 : ℚ)) (by norm_num) (by norm_num)
    (fun i ↦ by simp [c, d, i.2])
  have hk_eq : k = 2 ^ (N - 1) := by
    have h2 : (2 : ℕ) ^ N = 2 ^ (N - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), pow_succ]
    exact Nat.cast_inj.mp (by rw [hk, hv, h2]; push_cast; ring)
  have hlam_eq : lam = 2 ^ (N - 2) := by
    have h2 : (2 : ℕ) ^ N = 2 ^ (N - 2) * 2 ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ N), pow_add]
    exact Nat.cast_inj.mp (by rw [hlam, hv, h2]; push_cast; ring)
  rw [hk_eq, hlam_eq] at hF
  obtain ⟨F', hF'⟩ := exists_nondisjoint_psedf_eq hv ⟨F, hF⟩
  exact ⟨F', hF', hF'.isNonDisjointSEDF⟩

/-- Corollary (`\label{generalPSEDFsparameterfriendly}` (i), `main.tex:448-458`): for
`z = a / b ∈ (0, 1)`, `m ≥ 2`, and `v = b^m * ∏ j, f j`, there exists a non-disjoint
`(v, m, v * z, v * z^2)`-PSEDF in `ZMod v`. -/
theorem cor_general_psedf_param_friendly_i {m a b : ℕ} (hm : 2 ≤ m) (hb : 1 ≤ b)
    {z : ℚ} (hz0 : 0 < z) (hz1 : z < 1) (hz : z = (a : ℚ) / (b : ℚ))
    (f : Fin (m + 1) → ℕ) (hf : ∀ j : Fin (m + 1), 1 ≤ f j) :
    let v := b ^ m * ∏ j : Fin (m + 1), f j
    let _ : NeZero v := ⟨(Nat.mul_pos (pow_pos hb m) (Finset.prod_pos fun j _ ↦ hf j)).ne'⟩
    ∃ k lam : ℕ, (k : ℚ) = (v : ℚ) * z ∧ (lam : ℚ) = (v : ℚ) * z ^ 2 ∧
      ∃ F : Fin m → Finset (ZMod v), IsNonDisjointPSEDF v m k lam F := by
  intro v _
  let d : Fin m → ℕ := fun i ↦ a * f i.castSucc
  let c : Fin (m + 1) → ℕ := fun j ↦ if j.1 < m then b * f j else f j
  have hv_prod : ∏ j : Fin (m + 1), c j = v := by
    rw [Fin.prod_univ_castSucc]
    have hfront : ∏ i : Fin m, c i.castSucc = b ^ m * ∏ i : Fin m, f i.castSucc := by
      have heq : (fun i : Fin m ↦ c i.castSucc) = fun i ↦ b * f i.castSucc := by
        ext i; simp [c, i.2]
      rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hlast : c (Fin.last m) = f (Fin.last m) := by simp [c]
    rw [hlast, hfront, mul_assoc, ← Fin.prod_univ_castSucc]
  have hfrac : ∀ i : Fin m, (d i : ℚ) / (c i.castSucc : ℚ) = z := fun i ↦ by
    have hfi : (f i.castSucc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hf i.castSucc))
    have hci : c i.castSucc = b * f i.castSucc := by simp [c, i.2]
    rw [hci, hz]; dsimp [d]; push_cast; field_simp
  have : NeZero (∏ j : Fin (m + 1), c j) := by rw [hv_prod]; infer_instance
  obtain ⟨k, lam, hk, hlam, F, hF⟩ := thm_general_psedf hm d c
    (fun j ↦ by
      dsimp [c]; split_ifs
      · exact Nat.mul_pos hb (hf j)
      · exact hf j)
    hz0 hz1 hfrac
  rw [hv_prod] at hk hlam
  obtain ⟨F', hF'⟩ := exists_nondisjoint_psedf_eq hv_prod ⟨F, hF⟩
  exact ⟨k, lam, hk, hlam, F', hF'⟩

/-- Corollary (`\label{generalPSEDFsparameterfriendly}` (ii), `main.tex:451, 457`): for
`b, m ≥ 2`, `f ≥ 1`, and `1 ≤ a < b`, there exists a non-disjoint
`(b^m * f, m, a * b^(m-1) * f, a^2 * b^(m-2) * f)`-PSEDF in `ZMod (b^m * f)`. -/
theorem cor_general_psedf_param_friendly_ii {b m f a : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (hf : 1 ≤ f) (ha1 : 1 ≤ a) (hab : a < b) :
    let v := b ^ m * f
    let _ : NeZero v := ⟨(Nat.mul_pos (pow_pos (by omega) m) hf).ne'⟩
    ∃ F : Fin m → Finset (ZMod v),
      IsNonDisjointPSEDF v m (a * b ^ (m - 1) * f) (a ^ 2 * b ^ (m - 2) * f) F := by
  intro v _
  let fseq : Fin (m + 1) → ℕ := fun j ↦ if j = 0 then f else 1
  have hprod_f : ∏ j : Fin (m + 1), fseq j = f := by
    rw [Fin.prod_univ_succ]; simp [fseq]
  have hvp : b ^ m * ∏ j : Fin (m + 1), fseq j = v := by rw [hprod_f]
  let z : ℚ := (a : ℚ) / (b : ℚ)
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have : NeZero (b ^ m * ∏ j : Fin (m + 1), fseq j) := by rw [hvp]; infer_instance
  obtain ⟨k, lam, hk, hlam, F, hF⟩ := cor_general_psedf_param_friendly_i hm (by omega)
    (div_pos (Nat.cast_pos.mpr ha1) hb_pos) ((div_lt_one hb_pos).mpr (Nat.cast_lt.mpr hab)) rfl
    fseq (fun j ↦ by dsimp [fseq]; split_ifs <;> omega)
  have hk_eq : k = a * b ^ (m - 1) * f := by
    have hbm : b ^ m = b ^ (m - 1) * b := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
    exact Nat.cast_inj.mp (by rw [hk, hvp]; dsimp [v]; rw [hbm]; push_cast [z]; field_simp)
  have hlam_eq : lam = a ^ 2 * b ^ (m - 2) * f := by
    have hbm : b ^ m = b ^ (m - 2) * b ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ m), pow_add]
    exact Nat.cast_inj.mp (by rw [hlam, hvp]; dsimp [v]; rw [hbm]; push_cast [z]; field_simp)
  rw [hk_eq, hlam_eq] at hF
  exact exists_nondisjoint_psedf_eq hvp ⟨F, hF⟩

/-- Corollary (`\label{cor:powers}` (i), `main.tex:462-470`): for `S > 1` and `N > 2`, there
exists a non-disjoint `(S^N, N, S^(N-1), S^(N-2))`-PSEDF and hence SEDF in `ZMod (S^N)`. -/
theorem cor_powers_i {S N : ℕ} (hS : 1 < S) (hN : 2 < N) :
    let _ : NeZero (S ^ N) := ⟨(pow_pos (by omega) N).ne'⟩
    ∃ F : Fin N → Finset (ZMod (S ^ N)),
      IsNonDisjointPSEDF (S ^ N) N (S ^ (N - 1)) (S ^ (N - 2)) F ∧
        IsNonDisjointSEDF (S ^ N) N (S ^ (N - 1)) ((N - 1) * S ^ (N - 2)) F := by
  intro _
  have : NeZero (S ^ N * 1) := by simpa using ‹NeZero (S ^ N)›
  obtain ⟨F, hF⟩ := cor_general_psedf_param_friendly_ii (b := S) (m := N) (f := 1) (a := 1)
    hS (by omega) (le_refl 1) (le_refl 1) hS
  obtain ⟨F', hF'⟩ := exists_nondisjoint_psedf_eq (mul_one (S ^ N)) ⟨F, hF⟩
  simp only [one_mul, one_pow, mul_one] at hF'
  exact ⟨F', hF', hF'.isNonDisjointSEDF⟩

/-- Corollary (`\label{cor:powers}` (ii), `main.tex:462-472`): for `1 ≤ x < y`, there exists a
non-disjoint `(y^2, 2, x * y, x^2)`-PSEDF and hence SEDF in `ZMod (y^2)`. -/
theorem cor_powers_ii {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    let _ : NeZero (y ^ 2) := ⟨(pow_pos (by omega) 2).ne'⟩
    ∃ F : Fin 2 → Finset (ZMod (y ^ 2)),
      IsNonDisjointPSEDF (y ^ 2) 2 (x * y) (x ^ 2) F ∧
        IsNonDisjointSEDF (y ^ 2) 2 (x * y) (x ^ 2) F := by
  intro _
  have : NeZero (y ^ 2 * 1) := by simpa using ‹NeZero (y ^ 2)›
  obtain ⟨F, hF⟩ := cor_general_psedf_param_friendly_ii (b := y) (m := 2) (f := 1) (a := x)
    (by omega) (le_refl 2) (le_refl 1) hx hxy
  obtain ⟨F', hF'⟩ := exists_nondisjoint_psedf_eq (mul_one (y ^ 2)) ⟨F, hF⟩
  simp only [Nat.reduceSub, pow_one, mul_one, pow_zero] at hF'
  exact ⟨F', hF', by simpa using hF'.isNonDisjointSEDF⟩

end GeneralPSEDF

/-! ### Multiset Block-Periodic MGPSEDF Construction (`main.tex:606-620`) -/

section MultisetBlockMGPSEDF

/-- Block-periodic integer sequence `X_i` on `ZMod a₀` for the multiset construction
(`main.tex:612-617`). -/
def mgpsedfBlockSeq (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ) : ZMod a₀ → ℕ :=
  fun t ↦
    let q := (t.val % a_prev) / a_curr
    if hq : q < k then l ⟨q, hq⟩ else 0

theorem mgpsedfBlockSeq_def (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ) :
    mgpsedfBlockSeq a₀ a_prev a_curr k l =
      fun t ↦
        let q := (t.val % a_prev) / a_curr
        if hq : q < k then l ⟨q, hq⟩ else 0 := by
  rfl

@[simp]
theorem mgpsedfBlockSeq_apply (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ)
    (t : ZMod a₀) :
    mgpsedfBlockSeq a₀ a_prev a_curr k l t =
      let q := (t.val % a_prev) / a_curr
      if hq : q < k then l ⟨q, hq⟩ else 0 := by
  rfl

/-- Multiset on `ZMod a₀` associated to `mgpsedfBlockSeq`. -/
def mgpsedfBlockMultiset (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ) [NeZero a₀] :
    Multiset (ZMod a₀) :=
  multisetOfSeq (mgpsedfBlockSeq a₀ a_prev a_curr k l)

theorem mgpsedfBlockMultiset_def (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ) [NeZero a₀] :
    mgpsedfBlockMultiset a₀ a_prev a_curr k l =
      multisetOfSeq (mgpsedfBlockSeq a₀ a_prev a_curr k l) := by
  rfl

@[simp]
theorem count_mgpsedfBlockMultiset (a₀ a_prev a_curr k : ℕ) (l : Fin k → ℕ) [NeZero a₀]
    (t : ZMod a₀) :
    (mgpsedfBlockMultiset a₀ a_prev a_curr k l).count t =
      mgpsedfBlockSeq a₀ a_prev a_curr k l t := by
  rw [mgpsedfBlockMultiset_def, count_multisetOfSeq]

private lemma sum_block_mgpsedf {a_prev a_curr b k : ℕ} (ha_curr : 0 < a_curr)
    (hprev : a_prev = b * a_curr) (hk : k ≤ b) (l : Fin k → ℕ) :
    ∑ r ∈ Finset.range a_prev,
      (if hq : r / a_curr < k then l ⟨r / a_curr, hq⟩ else 0) =
      (∑ s : Fin k, l s) * a_curr := by
  rw [hprev, sum_range_mul b a_curr]
  have hinner : ∀ q ∈ Finset.range b,
      ∑ r ∈ Finset.range a_curr,
        (if hq : (q * a_curr + r) / a_curr < k then l ⟨(q * a_curr + r) / a_curr, hq⟩ else 0) =
      (if hq : q < k then l ⟨q, hq⟩ else 0) * a_curr := by
    intro q _
    have hconst : ∀ r ∈ Finset.range a_curr,
        (if hq : (q * a_curr + r) / a_curr < k then l ⟨(q * a_curr + r) / a_curr, hq⟩ else 0) =
        if hq : q < k then l ⟨q, hq⟩ else 0 := fun r hr ↦ by
      have hdiv : (q * a_curr + r) / a_curr = q := by
        rw [mul_comm q a_curr, Nat.mul_add_div ha_curr,
          Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
      simp [hdiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_range_ite_lt_fin hk l]

private lemma card_mgpsedfBlockMultiset {a₀ a_prev a_curr b k : ℕ} [NeZero a₀]
    (ha_curr : 0 < a_curr) (hprev : a_prev = b * a_curr) (hdvd : a_prev ∣ a₀)
    (hk : k ≤ b) (l : Fin k → ℕ) :
    (mgpsedfBlockMultiset a₀ a_prev a_curr k l).card =
      (∑ s : Fin k, l s) * a_curr * (a₀ / a_prev) := by
  rw [mgpsedfBlockMultiset_def, card_multisetOfSeq, seqWeight_def, sum_zmod_eq_sum_range]
  simp_rw [mgpsedfBlockSeq_apply, zmod_val_natCast_mod_of_dvd hdvd]
  rw [sum_range_mod_eq_mul hdvd
      (fun r ↦ if hq : r / a_curr < k then l ⟨r / a_curr, hq⟩ else 0),
    sum_block_mgpsedf ha_curr hprev hk l]
  ring

private lemma crossCorr_mgpsedfBlockSeq {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b k : Fin m → ℕ) (l : ∀ i : Fin m, Fin (k i) → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hk : ∀ i : Fin m, 1 ≤ k i ∧ k i ≤ b i)
    {i j : Fin m} (hij : i < j) (δ : ZMod (a 0)) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    seqCrossCorr (mgpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (k i) (l i))
      (mgpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (k j) (l j)) δ =
      (a 0 / a i.castSucc) * ((∑ s : Fin (k i), l i s) *
        ((a i.succ / a j.castSucc) * ((∑ t : Fin (k j), l j t) * a j.succ))) := by
  intro _
  set P := a i.castSucc; set Si := a i.succ; set Q := a j.castSucc; set Sj := a j.succ
  have hP_dvd : P ∣ a 0 := block_chain_dvd a b hb (Fin.zero_le i.castSucc)
  have hQ_dvd : Q ∣ a 0 := block_chain_dvd a b hb (Fin.zero_le j.castSucc)
  have hQ_dvd_Si : Q ∣ Si := block_chain_dvd a b hb hij
  have hQ_dvd_P : Q ∣ P := block_chain_dvd a b hb (le_of_lt hij)
  rw [← ZMod.natCast_zmod_val δ, seqCrossCorr_eq_sum_range]
  have hterm : ∀ t : ℕ,
      mgpsedfBlockSeq (a 0) P Si (k i) (l i) (t : ZMod (a 0)) *
        mgpsedfBlockSeq (a 0) Q Sj (k j) (l j) (((t + δ.val : ℕ) : ZMod (a 0))) =
      (if hq : (t % P) / Si < k i then l i ⟨(t % P) / Si, hq⟩ else 0) *
        (if hq : ((t % P + δ.val) % Q) / Sj < k j then
          l j ⟨((t % P + δ.val) % Q) / Sj, hq⟩ else 0) := fun t ↦ by
    rw [mgpsedfBlockSeq_apply, mgpsedfBlockSeq_apply, zmod_val_natCast_mod_of_dvd hP_dvd t,
      zmod_val_natCast_mod_of_dvd hQ_dvd (t + δ.val), add_mod_of_dvd hQ_dvd_P]
  simp_rw [hterm]
  rw [sum_range_mod_eq_mul hP_dvd
    (fun r ↦ (if hq : r / Si < k i then l i ⟨r / Si, hq⟩ else 0) *
      (if hq : ((r + δ.val) % Q) / Sj < k j then l j ⟨((r + δ.val) % Q) / Sj, hq⟩ else 0))]
  congr 1
  have hP_eq : P = b i * Si := (hb i).2
  conv_lhs => rw [hP_eq, sum_range_mul (b i) Si]
  have hq_block : ∀ q ∈ Finset.range (b i),
      ∑ u ∈ Finset.range Si,
        (if hq : (q * Si + u) / Si < k i then l i ⟨(q * Si + u) / Si, hq⟩ else 0) *
          (if hq : ((q * Si + u + δ.val) % Q) / Sj < k j then
            l j ⟨((q * Si + u + δ.val) % Q) / Sj, hq⟩ else 0) =
      (if hq : q < k i then l i ⟨q, hq⟩ else 0) *
        ((Si / Q) * ((∑ t : Fin (k j), l j t) * Sj)) := by
    intro q _
    have hcoeff : ∀ u ∈ Finset.range Si,
        (if hq : (q * Si + u) / Si < k i then l i ⟨(q * Si + u) / Si, hq⟩ else 0) =
          if hq : q < k i then l i ⟨q, hq⟩ else 0 := fun u hu ↦ by
      have hdiv : (q * Si + u) / Si = q := by
        rw [mul_comm q Si, Nat.mul_add_div (ha i.succ),
          Nat.div_eq_of_lt (Finset.mem_range.mp hu), add_zero]
      simp [hdiv]
    have hsum_u : ∑ u ∈ Finset.range Si,
        (if hq : (q * Si + u) / Si < k i then l i ⟨(q * Si + u) / Si, hq⟩ else 0) *
          (if hq : ((q * Si + u + δ.val) % Q) / Sj < k j then
            l j ⟨((q * Si + u + δ.val) % Q) / Sj, hq⟩ else 0) =
        (if hq : q < k i then l i ⟨q, hq⟩ else 0) *
          ∑ u ∈ Finset.range Si,
            if hq : ((q * Si + u + δ.val) % Q) / Sj < k j then
              l j ⟨((q * Si + u + δ.val) % Q) / Sj, hq⟩ else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by rw [hcoeff u hu]
    rw [hsum_u]; congr 1
    have hmod_u : ∀ u : ℕ,
        (if hq : ((q * Si + u + δ.val) % Q) / Sj < k j then
          l j ⟨((q * Si + u + δ.val) % Q) / Sj, hq⟩ else 0) =
        if hq : ((u % Q + (q * Si + δ.val)) % Q) / Sj < k j then
          l j ⟨((u % Q + (q * Si + δ.val)) % Q) / Sj, hq⟩ else 0 := fun u ↦ by
      have harg : (q * Si + u + δ.val) % Q = (u % Q + (q * Si + δ.val)) % Q := by
        rw [show q * Si + u + δ.val = u + (q * Si + δ.val) by ring, add_mod_of_dvd (dvd_refl Q)]
      simp only [harg]
    simp_rw [hmod_u]
    rw [sum_range_mod_eq_mul hQ_dvd_Si
      (fun r ↦ if hq : ((r + (q * Si + δ.val)) % Q) / Sj < k j then
        l j ⟨((r + (q * Si + δ.val)) % Q) / Sj, hq⟩ else 0)]
    congr 1
    rw [sum_range_add_mod (ha j.castSucc) (q * Si + δ.val)
      (fun r ↦ if hq : r / Sj < k j then l j ⟨r / Sj, hq⟩ else 0)]
    exact sum_block_mgpsedf (ha j.succ) (hb j).2 (hk j).2 (l j)
  rw [Finset.sum_congr rfl hq_block, ← Finset.sum_mul, sum_range_ite_lt_fin (hk i).2 (l i)]

/-- Explicit block-periodic non-disjoint MGPSEDF witness (`main.tex:606-620`, generalized to
all `m : ℕ`). -/
theorem mgpsedfBlockMultiset_isNonDisjointMGPSEDF {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b k : Fin m → ℕ) (l : ∀ i : Fin m, Fin (k i) → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hk : ∀ i : Fin m, 1 ≤ k i ∧ k i ≤ b i) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    let L : Fin m → ℕ := fun i ↦ (∑ s : Fin (k i), l i s) * a i.succ
    let sz : Fin m → ℕ := fun i ↦ L i * (a 0 / a i.castSucc)
    let M : Fin m → Multiset (ZMod (a 0)) :=
      fun i ↦ mgpsedfBlockMultiset (a 0) (a i.castSucc) (a i.succ) (k i) (l i)
    Multiset.IsNonDisjointMGPSEDF (a 0) m sz M ∧
      Multiset.mgpsedfLambdaMatrix (a 0) sz = Matrix.of fun i j ↦
        if i = j then 0 else (a 0 * L i * L j) / (a i.castSucc * a j.castSucc) := by
  intro _ L sz M
  have hmg : Multiset.IsNonDisjointMGPSEDF (a 0) m sz M := by
    refine Multiset.IsNonDisjointMGPSEDF.of_const (ZMod.card (a 0)) (Fintype.card_fin m) ?_ ?_
    · exact fun i ↦ card_mgpsedfBlockMultiset (ha i.succ) (hb i).2
        (block_chain_dvd a b hb (Fin.zero_le i.castSucc)) (hk i).2 (l i)
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(a 0 / a i.castSucc) * ((∑ s : Fin (k i), l i s) *
            ((a i.succ / a j.castSucc) * ((∑ t : Fin (k j), l j t) * a j.succ))), fun δ ↦ ?_⟩
        rw [← neg_neg δ, Multiset.addDiffCount_neg_comm]
        have hmul := (thm_multi_seq
          (mgpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (k i) (l i))
          (mgpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (k j) (l j))).1 (-δ)
        rw [← mgpsedfBlockMultiset_def, ← mgpsedfBlockMultiset_def] at hmul
        exact hmul ▸ crossCorr_mgpsedfBlockSeq a b k l ha hb hk hlt (-δ)
      · refine ⟨(a 0 / a j.castSucc) * ((∑ t : Fin (k j), l j t) *
            ((a j.succ / a i.castSucc) * ((∑ s : Fin (k i), l i s) * a i.succ))), fun δ ↦ ?_⟩
        have hmul := (thm_multi_seq
          (mgpsedfBlockSeq (a 0) (a j.castSucc) (a j.succ) (k j) (l j))
          (mgpsedfBlockSeq (a 0) (a i.castSucc) (a i.succ) (k i) (l i))).1 δ
        rw [← mgpsedfBlockMultiset_def, ← mgpsedfBlockMultiset_def] at hmul
        exact hmul ▸ crossCorr_mgpsedfBlockSeq a b k l ha hb hk hgt δ
  refine ⟨hmg, ?_⟩
  ext i j
  rw [Multiset.mgpsedfLambdaMatrix_apply, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact block_lambda_entry_eq (ha 0) (ha i.castSucc) (ha j.castSucc)
      (block_chain_dvd a b hb (Fin.zero_le i.castSucc))
      (block_chain_dvd a b hb (Fin.zero_le j.castSucc)) rfl rfl (hmg.dvd_mul hij)

/-- Theorem (`main.tex:606-620`, multiset analogue of `\label{GPSEDFblock}`, generalized to all
`m : ℕ`): given positive divisors `a : Fin (m + 1) → ℕ` with `a i.castSucc = b i * a i.succ`
(`2 ≤ b i`), `1 ≤ k i ≤ b i`, and multiplicities `l : ∀ i : Fin m, Fin (k i) → ℕ`, there exists
a non-disjoint `(a 0, m; (∑ s, l i s) * a i.succ * (a 0 / a i.castSucc))`-MGPSEDF in `ZMod (a 0)`
with explicit `λ`-matrix. -/
theorem thm_mgpsedf_block {m : ℕ}
    (a : Fin (m + 1) → ℕ) (b k : Fin m → ℕ) (l : ∀ i : Fin m, Fin (k i) → ℕ)
    (ha : ∀ j, 0 < a j) (hb : ∀ i : Fin m, 2 ≤ b i ∧ a i.castSucc = b i * a i.succ)
    (hk : ∀ i : Fin m, 1 ≤ k i ∧ k i ≤ b i) :
    let _ : NeZero (a 0) := ⟨(ha 0).ne'⟩
    let L : Fin m → ℕ := fun i ↦ (∑ s : Fin (k i), l i s) * a i.succ
    let sz : Fin m → ℕ := fun i ↦ L i * (a 0 / a i.castSucc)
    (∃ M : Fin m → Multiset (ZMod (a 0)), Multiset.IsNonDisjointMGPSEDF (a 0) m sz M) ∧
      Multiset.mgpsedfLambdaMatrix (a 0) sz = Matrix.of fun i j ↦
        if i = j then 0 else (a 0 * L i * L j) / (a i.castSucc * a j.castSucc) :=
  let h := mgpsedfBlockMultiset_isNonDisjointMGPSEDF a b k l ha hb hk
  ⟨⟨_, h.1⟩, h.2⟩

end MultisetBlockMGPSEDF

end

end Papers.arxiv_2403_16284
