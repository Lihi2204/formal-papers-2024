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
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 3 (Part 2): Modular Two-Set and Coprime GPSEDF Constructions

This file formalizes the modular arithmetic constructions in Section 3 (`main.tex:476-602`) of
Huczynska and Hume (`arXiv:2403.16284`):

- **Two-set modular GPSEDFs (`\label{modularGPSEDF2}`, `main.tex:478-565`)**:
  `modularSeqA`, `modularSetA`, `modularSeqB`, `modularSetB`, `modularSet_isNonDisjointGPSEDF`,
  `thm_modular_gpsedf2`, `cor_modular_gpsedf2_count` (`a.choose k₂ ^ b * b.choose k₁` distinct
  families), and `example_fullcycorder` (`ZMod 20`).
- **Coprime modular GPSEDFs (`\label{ModCoprime}`, `main.tex:569-602`)**:
  `modCoprimeSeq`, `modCoprimeSet`, `modCoprimeSet_isNonDisjointGPSEDF`, `thm_mod_coprime_i`,
  `thm_mod_coprime_ii` (allowing `0 ≤ μ i ≤ a i - 1`), `thm_mod_coprime`, and
  `example_mod_coprime_zmod15` (`ZMod 15`).
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma ite_one_zero_eq_one (P : Prop) [Decidable P] :
    ((if P then (1 : ℕ) else 0) = 1) ↔ P := by
  split_ifs with h <;> simp [h]

private lemma zmod_forall_fin {n : ℕ} [NeZero n] {P : ZMod n → Prop}
    (h : ∀ k : Fin n, P (k.1 : ZMod n)) (t : ZMod n) : P t := by
  simpa only [ZMod.natCast_zmod_val] using h ⟨t.val, ZMod.val_lt t⟩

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

private lemma zmod_val_natCast_mod_of_dvd {a₀ p : ℕ} (hp : p ∣ a₀) (n : ℕ) :
    ((n : ZMod a₀).val) % p = n % p := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hp]

private lemma add_mod_of_dvd {n p q δ : ℕ} (hqp : q ∣ p) :
    (n % p + δ) % q = (n + δ) % q := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd n hqp, ← Nat.add_mod]

end PrivateHelpers

public section

/-! ### Two-Set Modular Construction and Counting (`main.tex:478-565`) -/

section ModularTwoSet

/-- Binary sequence `X` on `ZMod (a * b)` supporting all elements in congruence classes `S ⊆ ZMod b`
(`\label{modularGPSEDF2}`, `main.tex:486-489`). -/
def modularSeqA (a b : ℕ) (S : Finset (ZMod b)) : ZMod (a * b) → ℕ :=
  fun t ↦ if ZMod.castHom (dvd_mul_left b a) (ZMod b) t ∈ S then 1 else 0

theorem modularSeqA_def (a b : ℕ) (S : Finset (ZMod b)) :
    modularSeqA a b S =
      fun t ↦ if ZMod.castHom (dvd_mul_left b a) (ZMod b) t ∈ S then 1 else 0 := by
  rfl

@[simp]
theorem modularSeqA_apply (a b : ℕ) (S : Finset (ZMod b)) (t : ZMod (a * b)) :
    modularSeqA a b S t = if ZMod.castHom (dvd_mul_left b a) (ZMod b) t ∈ S then 1 else 0 := by
  rfl

/-- `modularSeqA` is binary. -/
theorem isBinarySeq_modularSeqA (a b : ℕ) (S : Finset (ZMod b)) :
    IsBinarySeq (modularSeqA a b S) := by
  rw [isBinarySeq_iff]
  intro t; rw [modularSeqA_apply]; split_ifs <;> simp

/-- Subset `A ⊆ ZMod (a * b)` corresponding to `modularSeqA a b S`. -/
def modularSetA (a b : ℕ) [NeZero (a * b)] (S : Finset (ZMod b)) : Finset (ZMod (a * b)) :=
  finsetOfSeq (modularSeqA a b S)

theorem modularSetA_def (a b : ℕ) [NeZero (a * b)] (S : Finset (ZMod b)) :
    modularSetA a b S = finsetOfSeq (modularSeqA a b S) := by
  rfl

@[simp]
theorem mem_modularSetA {a b : ℕ} [NeZero (a * b)] {S : Finset (ZMod b)} {t : ZMod (a * b)} :
    t ∈ modularSetA a b S ↔ ZMod.castHom (dvd_mul_left b a) (ZMod b) t ∈ S := by
  rw [modularSetA_def, mem_finsetOfSeq, modularSeqA_apply, ite_one_zero_eq_one]

/-- Binary sequence `Y` on `ZMod (a * b)` selecting quotient digits `R i ⊆ Fin a` in each
congruence class `i : ZMod b` (`\label{modularGPSEDF2}`, `main.tex:491-494`). -/
def modularSeqB (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a)) :
    ZMod (a * b) → ℕ :=
  fun t ↦
    if (⟨t.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ ZMod.val_lt t)⟩ : Fin a) ∈
        R (ZMod.castHom (dvd_mul_left b a) (ZMod b) t) then 1 else 0

theorem modularSeqB_def (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a)) :
    modularSeqB a b R = fun t ↦
      if (⟨t.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ ZMod.val_lt t)⟩ : Fin a) ∈
          R (ZMod.castHom (dvd_mul_left b a) (ZMod b) t) then 1 else 0 := by
  rfl

@[simp]
theorem modularSeqB_apply (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a))
    (t : ZMod (a * b)) :
    modularSeqB a b R t =
      if (⟨t.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ ZMod.val_lt t)⟩ : Fin a) ∈
          R (ZMod.castHom (dvd_mul_left b a) (ZMod b) t) then 1 else 0 := by
  rfl

/-- `modularSeqB` is binary. -/
theorem isBinarySeq_modularSeqB (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a)) :
    IsBinarySeq (modularSeqB a b R) := by
  rw [isBinarySeq_iff]
  intro t; rw [modularSeqB_apply]; split_ifs <;> simp

/-- Subset `B ⊆ ZMod (a * b)` corresponding to `modularSeqB a b R`. -/
def modularSetB (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a)) :
    Finset (ZMod (a * b)) :=
  finsetOfSeq (modularSeqB a b R)

theorem modularSetB_def (a b : ℕ) [NeZero (a * b)] (R : ZMod b → Finset (Fin a)) :
    modularSetB a b R = finsetOfSeq (modularSeqB a b R) := by
  rfl

@[simp]
theorem mem_modularSetB {a b : ℕ} [NeZero (a * b)] {R : ZMod b → Finset (Fin a)}
    {t : ZMod (a * b)} :
    t ∈ modularSetB a b R ↔
      (⟨t.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ ZMod.val_lt t)⟩ : Fin a) ∈
        R (ZMod.castHom (dvd_mul_left b a) (ZMod b) t) := by
  rw [modularSetB_def, mem_finsetOfSeq, modularSeqB_apply, ite_one_zero_eq_one]

private def modProdEquiv (a b : ℕ) [NeZero (a * b)] : Fin a × ZMod b ≃ ZMod (a * b) where
  toFun p := ((p.1.1 * b + p.2.val : ℕ) : ZMod (a * b))
  invFun t :=
    (⟨t.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ ZMod.val_lt t)⟩,
      ZMod.castHom (dvd_mul_left b a) (ZMod b) t)
  left_inv p := by
    have hb : NeZero b := ⟨fun hb0 ↦ NeZero.ne (a * b) (by simp [hb0])⟩
    have hlt : p.1.1 * b + p.2.val < a * b := by
      have := ZMod.val_lt p.2; have := p.1.2
      calc p.1.1 * b + p.2.val < p.1.1 * b + b := Nat.add_lt_add_left ‹_› _
        _ = (p.1.1 + 1) * b := by ring
        _ ≤ a * b := Nat.mul_le_mul_right b ‹_›
    have hval : (((p.1.1 * b + p.2.val : ℕ) : ZMod (a * b))).val = p.1.1 * b + p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply Prod.ext
    · ext; dsimp only
      rw [hval, mul_comm p.1.1 b, Nat.mul_add_div (Nat.pos_of_ne_zero hb.ne),
        Nat.div_eq_of_lt (ZMod.val_lt p.2), add_zero]
    · simp [map_add, map_mul]
  right_inv t := by
    have hb : NeZero b := ⟨fun hb0 ↦ NeZero.ne (a * b) (by simp [hb0])⟩
    have hcast : (ZMod.castHom (dvd_mul_left b a) (ZMod b) t).val = t.val % b := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t, map_natCast, ZMod.val_natCast]
    dsimp only; rw [hcast, Nat.div_add_mod' t.val b, ZMod.natCast_zmod_val]

private lemma modProdEquiv_cast (a b : ℕ) [NeZero (a * b)] (q : Fin a) (s : ZMod b) :
    ZMod.castHom (dvd_mul_left b a) (ZMod b) (modProdEquiv a b (q, s)) = s :=
  (Prod.ext_iff.mp ((modProdEquiv a b).left_inv (q, s))).2

private lemma mem_modularSetB_iff_symm {a b : ℕ} [NeZero (a * b)] {R : ZMod b → Finset (Fin a)}
    {t : ZMod (a * b)} :
    t ∈ modularSetB a b R ↔ ((modProdEquiv a b).symm t).1 ∈ R ((modProdEquiv a b).symm t).2 := by
  rw [mem_modularSetB]; rfl

private lemma mem_modularSetB_equiv {a b : ℕ} [NeZero (a * b)] {R : ZMod b → Finset (Fin a)}
    {q : Fin a} {s : ZMod b} :
    modProdEquiv a b (q, s) ∈ modularSetB a b R ↔ q ∈ R s := by
  rw [mem_modularSetB_iff_symm, (modProdEquiv a b).symm_apply_apply]

private lemma card_modularSetA {a b : ℕ} [NeZero (a * b)] (S : Finset (ZMod b)) :
    #(modularSetA a b S) = #S * a := by
  have hb : NeZero b := ⟨fun hb0 ↦ NeZero.ne (a * b) (by simp [hb0])⟩
  have heq : modularSetA a b S =
      ((Finset.univ : Finset (Fin a)) ×ˢ S).map (modProdEquiv a b).toEmbedding := by
    ext t
    simp only [mem_modularSetA, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ht ↦ ⟨(modProdEquiv a b).symm t, ht, (modProdEquiv a b).apply_symm_apply t⟩,
      fun ⟨⟨q, s⟩, hs, h⟩ ↦ by subst h; simpa only [modProdEquiv_cast] using hs⟩
  rw [heq, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma card_modularSetB {a b k₂ : ℕ} [NeZero (a * b)] (R : ZMod b → Finset (Fin a))
    (hR : ∀ i : ZMod b, #(R i) = k₂) :
    #(modularSetB a b R) = k₂ * b := by
  have hb : NeZero b := ⟨fun hb0 ↦ NeZero.ne (a * b) (by simp [hb0])⟩
  let P : Finset (Fin a × ZMod b) := Finset.univ.filter fun p ↦ p.1 ∈ R p.2
  have heq : modularSetB a b R = P.map (modProdEquiv a b).toEmbedding := by
    ext t
    simp only [mem_modularSetB_iff_symm, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.coe_toEmbedding, P]
    exact ⟨fun ht ↦ ⟨(modProdEquiv a b).symm t, ht, (modProdEquiv a b).apply_symm_apply t⟩,
      fun ⟨⟨q, s⟩, hqs, h⟩ ↦ by subst h; simpa only [Equiv.symm_apply_apply] using hqs⟩
  have hP : #P = ∑ s : ZMod b, #(R s) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P)
      (t := (Finset.univ : Finset (ZMod b))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hp
        exact hp.2 ▸ hp.1)
      (fun p₁ h₁ p₂ h₂ heq1 ↦ by
        simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext heq1 (h₁.2.trans h₂.2.symm))
      (fun q hq ↦ ⟨(q, s), by simp [P, hq], rfl⟩)
  rw [heq, Finset.card_map, hP, Finset.sum_congr rfl fun s _ ↦ hR s, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]

/-- Explicit two-set modular construction (`\label{modularGPSEDF2}`, `main.tex:478-508`):
for `S ⊆ ZMod b` of size `k₁` and `R : ZMod b → Finset (Fin a)` with `#(R i) = k₂` for all `i`,
`![modularSetA a b S, modularSetB a b R]` is a non-disjoint `(a * b, 2; k₁ * a, k₂ * b)`-GPSEDF
in `ZMod (a * b)`. -/
theorem modularSet_isNonDisjointGPSEDF {a b k₁ k₂ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (S : Finset (ZMod b)) (R : ZMod b → Finset (Fin a))
    (hS : #S = k₁) (hR : ∀ i : ZMod b, #(R i) = k₂) :
    let v := a * b
    let _ : NeZero v := ⟨(Nat.mul_pos ha hb).ne'⟩
    IsNonDisjointGPSEDF v 2 ![k₁ * a, k₂ * b] ![modularSetA a b S, modularSetB a b R] := by
  intro v _
  have hb_ne : NeZero b := ⟨(by omega : b ≠ 0)⟩
  have hcorr : ∀ δ : ZMod v,
      seqCrossCorr (modularSeqA a b S) (modularSeqB a b R) δ = k₁ * k₂ := by
    intro δ
    rw [seqCrossCorr_def, ← Fintype.sum_equiv (modProdEquiv a b)
      (fun p : Fin a × ZMod b ↦ modularSeqA a b S (modProdEquiv a b p) *
        modularSeqB a b R (modProdEquiv a b p + δ))
      (fun t : ZMod v ↦ modularSeqA a b S t * modularSeqB a b R (t + δ)) (fun _ ↦ rfl),
      Fintype.sum_prod_type_right]
    have hinner : ∀ s : ZMod b,
        ∑ q : Fin a, modularSeqA a b S (modProdEquiv a b (q, s)) *
          modularSeqB a b R (modProdEquiv a b (q, s) + δ) = if s ∈ S then k₂ else 0 := by
      intro s
      have hA : ∀ q : Fin a, modularSeqA a b S (modProdEquiv a b (q, s)) =
          if s ∈ S then 1 else 0 := fun q ↦ by rw [modularSeqA_apply, modProdEquiv_cast]
      simp_rw [hA]
      by_cases hs : s ∈ S
      · simp only [hs, ↓reduceIte, one_mul]
        let s' : ZMod b := s + ZMod.castHom (dvd_mul_left b a) (ZMod b) δ
        let φ : Fin a → Fin a := fun q ↦ ((modProdEquiv a b).symm (modProdEquiv a b (q, s) + δ)).1
        have hφ_inj : Function.Injective φ := fun q₁ q₂ hq ↦ by
          have h2 : ((modProdEquiv a b).symm (modProdEquiv a b (q₁, s) + δ)).2 =
              ((modProdEquiv a b).symm (modProdEquiv a b (q₂, s) + δ)).2 := by
            change ZMod.castHom (dvd_mul_left b a) (ZMod b) (modProdEquiv a b (q₁, s) + δ) =
              ZMod.castHom (dvd_mul_left b a) (ZMod b) (modProdEquiv a b (q₂, s) + δ)
            simp only [map_add, modProdEquiv_cast]
          have hadd := (modProdEquiv a b).symm.injective (Prod.ext hq h2)
          exact (Prod.ext_iff.mp ((modProdEquiv a b).injective (add_right_cancel hadd))).1
        have hφ_bij : Function.Bijective φ :=
          (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
        have hB : ∀ q : Fin a, modularSeqB a b R (modProdEquiv a b (q, s) + δ) =
            if φ q ∈ R s' then 1 else 0 := fun q ↦ by
          rw [modularSeqB_apply]
          have hsnd : ZMod.castHom (dvd_mul_left b a) (ZMod b) (modProdEquiv a b (q, s) + δ) =
              s' := by simp only [map_add, modProdEquiv_cast, s']
          rw [hsnd]; rfl
        simp_rw [hB]
        exact (Equiv.sum_comp (Equiv.ofBijective φ hφ_bij)
          (fun r ↦ if r ∈ R s' then 1 else 0)).trans (by simp [hR s'])
      · simp [hs]
    simp_rw [hinner]
    simp [Finset.sum_ite_mem, hS]
  refine IsNonDisjointGPSEDF.of_const (ZMod.card v) (Fintype.card_fin 2) ?_ ?_
  · intro i; rcases finTwo_eq i with rfl | rfl
    · simp [card_modularSetA, hS]
    · simp [card_modularSetB R hR]
  · intro i j hij
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · exact absurd rfl hij
    · refine ⟨k₁ * k₂, fun δ ↦ ?_⟩
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← neg_neg δ, Finset.addDiffCount_neg_comm]
      have hbin := (thm_bin_seq_sets (isBinarySeq_modularSeqA a b S)
        (isBinarySeq_modularSeqB a b R)).1 (-δ)
      rw [← modularSetA_def, ← modularSetB_def] at hbin
      exact hbin ▸ hcorr (-δ)
    · refine ⟨k₁ * k₂, fun δ ↦ ?_⟩
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hbin := (thm_bin_seq_sets (isBinarySeq_modularSeqA a b S)
        (isBinarySeq_modularSeqB a b R)).1 δ
      rw [← modularSetA_def, ← modularSetB_def] at hbin
      exact hbin ▸ hcorr δ
    · exact absurd rfl hij

/-- Theorem (`\label{modularGPSEDF2}`, `main.tex:478-508`): for `v = a * b`, `1 ≤ k₁ ≤ b - 1`, and
`1 ≤ k₂ ≤ a - 1`, there exists a non-disjoint `(v, 2, k₁ * a, k₂ * b)`-GPSEDF in `ZMod v`. -/
theorem thm_modular_gpsedf2 {a b k₁ k₂ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk₁ : 1 ≤ k₁ ∧ k₁ ≤ b - 1) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ a - 1) :
    let v := a * b
    let _ : NeZero v := ⟨(Nat.mul_pos ha hb).ne'⟩
    ∃ F : Fin 2 → Finset (ZMod v), IsNonDisjointGPSEDF v 2 ![k₁ * a, k₂ * b] F := by
  intro v _
  have hb_ne : NeZero b := ⟨(by omega : b ≠ 0)⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod b)))
    (by rw [Finset.card_univ, ZMod.card]; omega : k₁ ≤ _)
  obtain ⟨R₀, -, hR₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin a)))
    (by rw [Finset.card_univ, Fintype.card_fin]; omega : k₂ ≤ _)
  exact ⟨![modularSetA a b S, modularSetB a b (fun _ ↦ R₀)],
    modularSet_isNonDisjointGPSEDF ha hb S (fun _ ↦ R₀) hS (fun _ ↦ hR₀)⟩

private lemma modularSetA_ne_modularSetB {a b k₁ k₂ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk₁ : 1 ≤ k₁) (hk₂ : k₂ ≤ a - 1) (S : Finset (ZMod b))
    (R : ZMod b → Finset (Fin a)) (hS : #S = k₁) (hR : ∀ i : ZMod b, #(R i) = k₂) :
    let _ : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
    modularSetA a b S ≠ modularSetB a b R := by
  intro _ heq
  have hb_ne : NeZero b := ⟨(by omega : b ≠ 0)⟩
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  let fiberA := (Finset.univ : Finset (Fin a)).image fun q ↦ modProdEquiv a b (q, s₀)
  have hsubA : fiberA ⊆ modularSetA a b S := fun t ht ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ht
    rw [mem_modularSetA, modProdEquiv_cast]; exact hs₀
  have hsubR : fiberA ⊆ (R s₀).image (fun q ↦ modProdEquiv a b (q, s₀)) := fun t ht ↦ by
    have htB : t ∈ modularSetB a b R := heq ▸ hsubA ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (mem_modularSetB_equiv.mp htB)
  have hcard_fiber : #fiberA = a := by
    rw [Finset.card_image_of_injective _ (fun q₁ q₂ h ↦
      (Prod.ext_iff.mp ((modProdEquiv a b).injective h)).1), Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hsubR
  have himg_le : #((R s₀).image (fun q ↦ modProdEquiv a b (q, s₀))) ≤ #(R s₀) :=
    Finset.card_image_le
  have := hR s₀; rw [hcard_fiber] at hle; omega

/-- Corollary (`main.tex:510-520`): there exist at least `a.choose k₂ ^ b * b.choose k₁`
distinct two-element families `{A, B}` of subsets of `ZMod (a * b)` forming non-disjoint
`(a * b, 2, k₁ * a, k₂ * b)`-GPSEDFs. -/
theorem cor_modular_gpsedf2_count {a b k₁ k₂ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk₁ : 1 ≤ k₁ ∧ k₁ ≤ b - 1) (hk₂ : 1 ≤ k₂ ∧ k₂ ≤ a - 1) :
    let v := a * b
    let _ : NeZero v := ⟨(Nat.mul_pos ha hb).ne'⟩
    ∃ ℱ : Finset (Finset (Finset (ZMod v))),
      #ℱ = a.choose k₂ ^ b * b.choose k₁ ∧
      ∀ P ∈ ℱ, ∃ A B : Finset (ZMod v), P = {A, B} ∧ A ≠ B ∧
        IsNonDisjointGPSEDF v 2 ![k₁ * a, k₂ * b] ![A, B] := by
  intro v _
  have hb_ne : NeZero b := ⟨(by omega : b ≠ 0)⟩
  let Sset : Finset (Finset (ZMod b)) := (Finset.univ : Finset (ZMod b)).powersetCard k₁
  let Rset : Finset (ZMod b → Finset (Fin a)) :=
    Fintype.piFinset fun _ : ZMod b ↦ (Finset.univ : Finset (Fin a)).powersetCard k₂
  let mkPair : Finset (ZMod b) × (ZMod b → Finset (Fin a)) → Finset (Finset (ZMod v)) :=
    fun p ↦ {modularSetA a b p.1, modularSetB a b p.2}
  let ℱ : Finset (Finset (Finset (ZMod v))) := (Sset ×ˢ Rset).image mkPair
  have hinj : Set.InjOn mkPair ((Sset ×ˢ Rset : Finset _) : Set _) := by
    rintro ⟨S₁, R₁⟩ h1 ⟨S₂, R₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hS₁ : #S₁ = k₁ := (Finset.mem_powersetCard.mp h1.1).2
    have hS₂ : #S₂ = k₁ := (Finset.mem_powersetCard.mp h2.1).2
    have hR₁ : ∀ i, #(R₁ i) = k₂ := fun i ↦
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp h1.2) i)).2
    have hR₂ : ∀ i, #(R₂ i) = k₂ := fun i ↦
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp h2.2) i)).2
    have hpair : ({modularSetA a b S₁, modularSetB a b R₁} : Finset (Finset (ZMod v))) =
        {modularSetA a b S₂, modularSetB a b R₂} := heq
    have hA_mem : modularSetA a b S₁ ∈ ({modularSetA a b S₂, modularSetB a b R₂} :
        Finset (Finset (ZMod v))) := hpair ▸ Finset.mem_insert_self _ _
    have hA_eq : modularSetA a b S₁ = modularSetA a b S₂ := by
      rcases Finset.mem_insert.mp hA_mem with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h)
          (modularSetA_ne_modularSetB ha hb hk₁.1 hk₂.2 S₁ R₂ hS₁ hR₂)
    have hB_mem : modularSetB a b R₁ ∈ ({modularSetA a b S₂, modularSetB a b R₂} :
        Finset (Finset (ZMod v))) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hB_eq : modularSetB a b R₁ = modularSetB a b R₂ := by
      rcases Finset.mem_insert.mp hB_mem with h | h
      · exact absurd h.symm (modularSetA_ne_modularSetB ha hb hk₁.1 hk₂.2 S₂ R₁ hS₂ hR₁)
      · exact Finset.mem_singleton.mp h
    have hS_eq : S₁ = S₂ := by
      ext s
      have heqv : modProdEquiv a b (⟨0, ha⟩, s) ∈ modularSetA a b S₁ ↔
          modProdEquiv a b (⟨0, ha⟩, s) ∈ modularSetA a b S₂ := by rw [hA_eq]
      simpa only [mem_modularSetA, modProdEquiv_cast] using heqv
    have hR_eq : R₁ = R₂ := by
      ext s q
      have heqv : modProdEquiv a b (q, s) ∈ modularSetB a b R₁ ↔
          modProdEquiv a b (q, s) ∈ modularSetB a b R₂ := by rw [hB_eq]
      simpa only [mem_modularSetB_equiv] using heqv
    exact Prod.ext hS_eq hR_eq
  refine ⟨ℱ, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hScard : #Sset = b.choose k₁ := by simp [Sset, Finset.card_powersetCard, ZMod.card]
    have hRcard : #Rset = a.choose k₂ ^ b := by
      simp [Rset, Fintype.card_piFinset, Finset.card_powersetCard, ZMod.card]
    rw [hScard, hRcard, mul_comm]
  · intro P hP
    obtain ⟨⟨S, R⟩, hmem, rfl⟩ := Finset.mem_image.mp hP
    rw [Finset.mem_product] at hmem
    have hS : #S = k₁ := (Finset.mem_powersetCard.mp hmem.1).2
    have hR : ∀ i, #(R i) = k₂ := fun i ↦
      (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hmem.2) i)).2
    exact ⟨modularSetA a b S, modularSetB a b R, rfl,
      modularSetA_ne_modularSetB ha hb hk₁.1 hk₂.2 S R hS hR,
      modularSet_isNonDisjointGPSEDF ha hb S R hS hR⟩

/-- Example (`\label{ex:fullcycorder}`, `main.tex:524-565`): verifies the explicit `5 × 3` digit
table, resulting `20`-bit sequences `X` and `Y`, sets `A` and `B`, and
`IsNonDisjointGPSEDF 20 2 ![8, 15] ![A, B]` in `ZMod 20`. -/
theorem example_fullcycorder :
    let r : Fin 5 → Fin 3 → Fin 4 :=
      ![![0, 1, 3], ![0, 2, 3], ![0, 1, 2], ![1, 2, 3], ![0, 2, 3]]
    let yTable : Fin 5 → Fin 3 → ℕ :=
      ![![0, 5, 15], ![1, 11, 16], ![2, 7, 12], ![8, 13, 18], ![4, 14, 19]]
    let S : Finset (ZMod 5) := {1, 3}
    let R : ZMod 5 → Finset (Fin 4) := fun i ↦
      Finset.univ.image (r ⟨i.val, ZMod.val_lt i⟩)
    let X : Fin 20 → ℕ :=
      ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0]
    let Y : Fin 20 → ℕ :=
      ![1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1]
    let A : Finset (ZMod 20) := {1, 3, 6, 8, 11, 13, 16, 18}
    let B : Finset (ZMod 20) := {0, 1, 2, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19}
    (∀ (i : Fin 5) (j : Fin 3), (r i j).1 * 5 + i.1 = yTable i j) ∧
      (∀ t : Fin 20, modularSeqA 4 5 S (t.1 : ZMod 20) = X t) ∧
      (∀ t : Fin 20, modularSeqB 4 5 R (t.1 : ZMod 20) = Y t) ∧
      modularSetA 4 5 S = A ∧ modularSetB 4 5 R = B ∧
      IsNonDisjointGPSEDF 20 2 ![8, 15] ![A, B] := by
  intro r yTable S R X Y A B
  have htab : ∀ (i : Fin 5) (j : Fin 3), (r i j).1 * 5 + i.1 = yTable i j := by decide
  have hX : ∀ t : Fin 20, modularSeqA 4 5 S (t.1 : ZMod 20) = X t := fun t ↦ by
    rw [modularSeqA_apply]; fin_cases t <;> decide
  have hY : ∀ t : Fin 20, modularSeqB 4 5 R (t.1 : ZMod 20) = Y t := fun t ↦ by
    rw [modularSeqB_apply]; fin_cases t <;> decide
  have hA : modularSetA 4 5 S = A :=
    Finset.ext (zmod_forall_fin fun k ↦ by simp only [mem_modularSetA]; fin_cases k <;> decide)
  have hB : modularSetB 4 5 R = B :=
    Finset.ext (zmod_forall_fin fun k ↦ by simp only [mem_modularSetB]; fin_cases k <;> decide)
  have hS : #S = 2 := by decide
  have hR : ∀ i : ZMod 5, #(R i) = 3 := zmod_forall_fin fun k ↦ by fin_cases k <;> decide
  have hgp := modularSet_isNonDisjointGPSEDF (a := 4) (b := 5) (by decide) (by decide) S R hS hR
  dsimp only at hgp
  rw [hA, hB, show ![2 * 4, 3 * 5] = ![8, 15] by decide] at hgp
  exact ⟨htab, hX, hY, hA, hB, hgp⟩

end ModularTwoSet

/-! ### Coprime Modular Construction (`\label{ModCoprime}`, `main.tex:569-602`) -/

section ModularCoprime

/-- Periodic indicator sequence of multiples of `a` in `ZMod v` (`\label{ModCoprime}`,
`main.tex:578-581`). -/
def modCoprimeSeq (v a : ℕ) : ZMod v → ℕ :=
  fun t ↦ if t.val % a = 0 then 1 else 0

theorem modCoprimeSeq_def (v a : ℕ) :
    modCoprimeSeq v a = fun t ↦ if t.val % a = 0 then 1 else 0 := by
  rfl

@[simp]
theorem modCoprimeSeq_apply (v a : ℕ) (t : ZMod v) :
    modCoprimeSeq v a t = if t.val % a = 0 then 1 else 0 := by
  rfl

/-- `modCoprimeSeq` is binary. -/
theorem isBinarySeq_modCoprimeSeq (v a : ℕ) : IsBinarySeq (modCoprimeSeq v a) := by
  rw [isBinarySeq_iff]
  intro t; rw [modCoprimeSeq_apply]; split_ifs <;> simp

/-- Subset of multiples of `a` in `ZMod v` corresponding to `modCoprimeSeq v a`. -/
def modCoprimeSet (v a : ℕ) [NeZero v] : Finset (ZMod v) :=
  finsetOfSeq (modCoprimeSeq v a)

theorem modCoprimeSet_def (v a : ℕ) [NeZero v] :
    modCoprimeSet v a = finsetOfSeq (modCoprimeSeq v a) := by
  rfl

@[simp]
theorem mem_modCoprimeSet {v a : ℕ} [NeZero v] {t : ZMod v} :
    t ∈ modCoprimeSet v a ↔ t.val % a = 0 := by
  rw [modCoprimeSet_def, mem_finsetOfSeq, modCoprimeSeq_apply, ite_one_zero_eq_one]

private lemma card_modCoprimeSet {v a : ℕ} [NeZero v] (ha : 0 < a) (hdvd : a ∣ v) :
    #(modCoprimeSet v a) = v / a := by
  rw [modCoprimeSet_def, card_finsetOfSeq (isBinarySeq_modCoprimeSeq v a), seqWeight_def,
    sum_zmod_eq_sum_range]
  simp_rw [modCoprimeSeq_apply, zmod_val_natCast_mod_of_dvd hdvd]
  rw [sum_range_mod_eq_mul hdvd (fun r ↦ if r = 0 then 1 else 0),
    show ∑ r ∈ Finset.range a, (if r = 0 then 1 else 0) = 1 by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr; simp [hr]
      · intro h0; exact absurd (Finset.mem_range.mpr ha) h0, mul_one]

private lemma crossCorr_modCoprimeSeq {v a b : ℕ} [NeZero v] (ha : 0 < a) (hb : 0 < b)
    (hav : a ∣ v) (hbv : b ∣ v) (hcop : Nat.Coprime a b) (δ : ZMod v) :
    seqCrossCorr (modCoprimeSeq v a) (modCoprimeSeq v b) δ = v / (a * b) := by
  have hab_dvd : a * b ∣ v := hcop.mul_dvd_of_dvd_of_dvd hav hbv
  rw [← ZMod.natCast_zmod_val δ, seqCrossCorr_eq_sum_range]
  have hterm : ∀ t : ℕ,
      modCoprimeSeq v a (t : ZMod v) * modCoprimeSeq v b (((t + δ.val : ℕ) : ZMod v)) =
        (if (t % (a * b)) % a = 0 then 1 else 0) *
          (if ((t % (a * b)) + δ.val) % b = 0 then 1 else 0) := fun t ↦ by
    rw [modCoprimeSeq_apply, modCoprimeSeq_apply, zmod_val_natCast_mod_of_dvd hav t,
      zmod_val_natCast_mod_of_dvd hbv (t + δ.val),
      ← Nat.mod_mod_of_dvd t (dvd_mul_right a b), add_mod_of_dvd (dvd_mul_left b a)]
  simp_rw [hterm]
  rw [sum_range_mod_eq_mul hab_dvd
    (fun r ↦ (if r % a = 0 then 1 else 0) * (if (r + δ.val) % b = 0 then 1 else 0))]
  have hsplit : ∑ r ∈ Finset.range (a * b),
      (if r % a = 0 then 1 else 0) * (if (r + δ.val) % b = 0 then 1 else 0) =
      ∑ l ∈ Finset.range b, if (l * a + δ.val) % b = 0 then 1 else 0 := by
    rw [mul_comm a b, sum_range_mul b a]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s hs hs0; rw [Nat.mul_add_mod_of_lt (Finset.mem_range.mp hs)]; simp [hs0]
    · intro h0; exact absurd (Finset.mem_range.mpr ha) h0
  rw [hsplit]
  have hb_ne : NeZero b := ⟨hb.ne'⟩
  let u : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
  let l₀ : ℕ := (-(δ.val : ZMod b) * (u⁻¹ : (ZMod b)ˣ)).val
  have hl₀_lt : l₀ < b := ZMod.val_lt _
  have hiff : ∀ l : ℕ, l < b → ((l * a + δ.val) % b = 0 ↔ l = l₀) := fun l hl ↦ by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    have hcast : ((l * a + δ.val : ℕ) : ZMod b) =
        (l : ZMod b) * (u : ZMod b) + (δ.val : ZMod b) := by
      push_cast [u, ZMod.coe_unitOfCoprime]; rfl
    rw [hcast]
    constructor
    · intro hz
      have hlz : (l : ZMod b) = -(δ.val : ZMod b) * (u⁻¹ : (ZMod b)ˣ) := by
        calc (l : ZMod b) = (l : ZMod b) * ((u : ZMod b) * (u⁻¹ : (ZMod b)ˣ)) := by simp
          _ = ((l : ZMod b) * (u : ZMod b)) * (u⁻¹ : (ZMod b)ˣ) := by ring
          _ = -(δ.val : ZMod b) * (u⁻¹ : (ZMod b)ˣ) := by rw [eq_neg_of_add_eq_zero_left hz]
      have hv := congrArg ZMod.val hlz
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hl] at hv
    · rintro rfl
      rw [show (l₀ : ZMod b) = -(δ.val : ZMod b) * (u⁻¹ : (ZMod b)ˣ) from ZMod.natCast_zmod_val _]
      calc -(δ.val : ZMod b) * (u⁻¹ : (ZMod b)ˣ) * (u : ZMod b) + (δ.val : ZMod b)
          = -(δ.val : ZMod b) * ((u⁻¹ : (ZMod b)ˣ) * (u : ZMod b)) + (δ.val : ZMod b) := by ring
        _ = 0 := by simp
  have hsum1 : ∑ l ∈ Finset.range b, (if (l * a + δ.val) % b = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single l₀]
    · simp [(hiff l₀ hl₀_lt).mpr rfl]
    · intro l hl hne
      have hne0 : (l * a + δ.val) % b ≠ 0 :=
        fun h0 ↦ hne ((hiff l (Finset.mem_range.mp hl)).mp h0)
      simp [hne0]
    · intro hn; exact absurd (Finset.mem_range.mpr hl₀_lt) hn
  rw [hsum1, mul_one]

/-- Explicit coprime modular GPSEDF construction (`\label{ModCoprime}` (i),
`main.tex:569-593`). -/
theorem modCoprimeSet_isNonDisjointGPSEDF {v m : ℕ} (hv : 1 ≤ v) (a : Fin m → ℕ)
    (hdvd : ∀ i : Fin m, a i ∣ v) (hcop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) :
    let _ : NeZero v := ⟨by omega⟩
    IsNonDisjointGPSEDF v m (fun i ↦ v / a i) (fun i ↦ modCoprimeSet v (a i)) := by
  intro _
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ Nat.pos_of_dvd_of_pos (hdvd i) hv
  refine IsNonDisjointGPSEDF.of_const (ZMod.card v) (Fintype.card_fin m)
    (fun i ↦ card_modCoprimeSet (ha_pos i) (hdvd i)) ?_
  intro i j hij
  refine ⟨v / (a j * a i), fun δ ↦ ?_⟩
  have hbin := (thm_bin_seq_sets (isBinarySeq_modCoprimeSeq v (a j))
    (isBinarySeq_modCoprimeSeq v (a i))).1 δ
  rw [← modCoprimeSet_def, ← modCoprimeSet_def] at hbin
  exact hbin ▸ crossCorr_modCoprimeSeq (ha_pos j) (ha_pos i) (hdvd j) (hdvd i) (hcop hij.symm) δ

/-- Theorem (`\label{ModCoprime}` (i), `main.tex:569-572`): for pairwise coprime factors
`a : Fin m → ℕ` of `v ≥ 1`, there exists a non-disjoint `(v, m; v / a i)`-GPSEDF in `ZMod v`.
-/
theorem thm_mod_coprime_i {v m : ℕ} (hv : 1 ≤ v) (a : Fin m → ℕ)
    (hdvd : ∀ i : Fin m, a i ∣ v) (hcop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) :
    let _ : NeZero v := ⟨by omega⟩
    ∃ F : Fin m → Finset (ZMod v), IsNonDisjointGPSEDF v m (fun i ↦ v / a i) F :=
  ⟨_, modCoprimeSet_isNonDisjointGPSEDF hv a hdvd hcop⟩

/-- Theorem (`\label{ModCoprime}` (ii), `main.tex:573, 594`): for pairwise coprime factors
`a : Fin m → ℕ` of `v ≥ 1` and `0 ≤ μ i ≤ a i - 1`, there exists a non-disjoint
`(v, m; μ i * (v / a i))`-GPSEDF in `ZMod v`. -/
theorem thm_mod_coprime_ii {v m : ℕ} (hv : 1 ≤ v) (a μ : Fin m → ℕ)
    (hdvd : ∀ i : Fin m, a i ∣ v) (hcop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j))
    (hμ : ∀ i : Fin m, μ i ≤ a i - 1) :
    let _ : NeZero v := ⟨by omega⟩
    ∃ F : Fin m → Finset (ZMod v),
      IsNonDisjointGPSEDF v m (fun i ↦ μ i * (v / a i)) F := by
  intro _
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ Nat.pos_of_dvd_of_pos (hdvd i) hv
  have hbase := modCoprimeSet_isNonDisjointGPSEDF hv a hdvd hcop
  let g : ∀ i : Fin m, Fin (μ i) → ZMod v := fun _ r ↦ (r.1 : ZMod v)
  have hcast_zero : ∀ i (y : ZMod v), y ∈ modCoprimeSet v (a i) →
      ZMod.castHom (hdvd i) (ZMod (a i)) y = 0 := fun i y hy ↦ by
    rw [mem_modCoprimeSet, ← Nat.dvd_iff_mod_eq_zero] at hy
    have h1 : ZMod.castHom (hdvd i) (ZMod (a i)) y = (y.val : ZMod (a i)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
    rwa [h1, ZMod.natCast_eq_zero_iff]
  have hdisj : ∀ i : Fin m, Pairwise fun r s : Fin (μ i) ↦
      Disjoint ((modCoprimeSet v (a i)).image (g i r + ·))
        ((modCoprimeSet v (a i)).image (g i s + ·)) := fun i r s hrs ↦ by
    dsimp only; rw [Finset.disjoint_left]
    rintro x hxr hxs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxr
    obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp hxs
    have hcast := congrArg (ZMod.castHom (hdvd i) (ZMod (a i))) hz_eq
    simp only [map_add, g, map_natCast, hcast_zero i y hy, hcast_zero i z hz, add_zero] at hcast
    have hr_lt : r.1 < a i := by have := r.2; have := hμ i; have := ha_pos i; omega
    have hs_lt : s.1 < a i := by have := s.2; have := hμ i; have := ha_pos i; omega
    have hval := congrArg ZMod.val hcast
    have : NeZero (a i) := ⟨(ha_pos i).ne'⟩
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt,
      Nat.mod_eq_of_lt hr_lt] at hval
    exact hrs (Fin.ext hval.symm)
  have htr := thm_combinations_finset_translates_family hbase g hdisj
  rw [show (fun i : Fin m ↦ Fintype.card (Fin (μ i)) * (v / a i)) =
    fun i ↦ μ i * (v / a i) by ext i; simp] at htr
  exact ⟨_, htr⟩

/-- Theorem (`\label{ModCoprime}`, `main.tex:569-575`): combined statement of parts (i) and (ii).
-/
theorem thm_mod_coprime {v m : ℕ} (hv : 1 ≤ v) (a : Fin m → ℕ)
    (hdvd : ∀ i : Fin m, a i ∣ v) (hcop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) :
    let _ : NeZero v := ⟨by omega⟩
    (∃ F : Fin m → Finset (ZMod v), IsNonDisjointGPSEDF v m (fun i ↦ v / a i) F) ∧
      (∀ μ : Fin m → ℕ, (∀ i : Fin m, μ i ≤ a i - 1) →
        ∃ F : Fin m → Finset (ZMod v),
          IsNonDisjointGPSEDF v m (fun i ↦ μ i * (v / a i)) F) :=
  ⟨thm_mod_coprime_i hv a hdvd hcop, fun μ hμ ↦ thm_mod_coprime_ii hv a μ hdvd hcop hμ⟩

/-- Example (`main.tex:597-602`): in `ZMod 15`, `A₁ = {0, 5, 10}` and `A₂ = {0, 3, 6, 9, 12}` form
a non-disjoint `(15, 2, 3, 5)`-GPSEDF, and taking unions of translates yields `{B₁, B₂}`, a
non-disjoint `(15, 2, 9, 10)`-GPSEDF. -/
theorem example_mod_coprime_zmod15 :
    let A₁ : Finset (ZMod 15) := {0, 5, 10}
    let A₂ : Finset (ZMod 15) := {0, 3, 6, 9, 12}
    let B₁ : Finset (ZMod 15) := {0, 1, 2, 5, 6, 7, 10, 11, 12}
    let B₂ : Finset (ZMod 15) := {0, 1, 3, 4, 6, 7, 9, 10, 12, 13}
    IsNonDisjointGPSEDF 15 2 ![3, 5] ![A₁, A₂] ∧
      B₁ = Finset.univ.biUnion (fun r : Fin 3 ↦ A₁.image ((r.1 : ZMod 15) + ·)) ∧
      B₂ = Finset.univ.biUnion (fun r : Fin 2 ↦ A₂.image ((r.1 : ZMod 15) + ·)) ∧
      IsNonDisjointGPSEDF 15 2 ![9, 10] ![B₁, B₂] := by
  intro A₁ A₂ B₁ B₂
  let a : Fin 2 → ℕ := ![5, 3]
  have hdvd : ∀ i : Fin 2, a i ∣ 15 := fun i ↦ by fin_cases i <;> decide
  have hcop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hbase := modCoprimeSet_isNonDisjointGPSEDF (v := 15) (by decide) a hdvd hcop
  dsimp only at hbase
  have hA₁ : modCoprimeSet 15 (a 0) = A₁ :=
    Finset.ext (zmod_forall_fin fun k ↦ by simp only [mem_modCoprimeSet]; fin_cases k <;> decide)
  have hA₂ : modCoprimeSet 15 (a 1) = A₂ :=
    Finset.ext (zmod_forall_fin fun k ↦ by simp only [mem_modCoprimeSet]; fin_cases k <;> decide)
  rw [show (fun i : Fin 2 ↦ modCoprimeSet 15 (a i)) = ![A₁, A₂] by
      ext i; fin_cases i <;> simp [hA₁, hA₂],
    show (fun i : Fin 2 ↦ 15 / a i) = ![3, 5] by ext i; fin_cases i <;> decide] at hbase
  have hB₁_eq : B₁ = Finset.univ.biUnion (fun r : Fin 3 ↦ A₁.image ((r.1 : ZMod 15) + ·)) :=
    Finset.ext (zmod_forall_fin fun k ↦ by fin_cases k <;> decide)
  have hB₂_eq : B₂ = Finset.univ.biUnion (fun r : Fin 2 ↦ A₂.image ((r.1 : ZMod 15) + ·)) :=
    Finset.ext (zmod_forall_fin fun k ↦ by fin_cases k <;> decide)
  let ι' : Fin 2 → Type := fun i ↦ Fin (![3, 2] i)
  let g : ∀ i : Fin 2, ι' i → ZMod 15 := fun _ r ↦ (r.1 : ZMod 15)
  have hdisj : ∀ i : Fin 2, Pairwise fun r s : ι' i ↦
      Disjoint ((![A₁, A₂] i).image (g i r + ·)) ((![A₁, A₂] i).image (g i s + ·)) :=
    fun i r s hrs ↦ by
      fin_cases i <;> fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | decide
  have htr := thm_combinations_finset_translates_family hbase g hdisj
  have hkB : (fun i : Fin 2 ↦ Fintype.card (ι' i) * ![3, 5] i) = ![9, 10] := by
    ext i; fin_cases i <;> decide
  have hFB : (fun i : Fin 2 ↦ Finset.univ.biUnion fun r : ι' i ↦ (![A₁, A₂] i).image (g i r + ·)) =
      ![B₁, B₂] := by
    refine funext fun i ↦ ?_; dsimp [ι', g]
    fin_cases i <;> [exact hB₁_eq.symm; exact hB₂_eq.symm]
  rw [hkB, hFB] at htr
  exact ⟨hbase, hB₁_eq, hB₂_eq, htr⟩

end ModularCoprime

end

end Papers.arxiv_2403_16284
