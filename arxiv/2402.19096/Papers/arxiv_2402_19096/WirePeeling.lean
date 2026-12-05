module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.WireFactorization

import Mathlib.Tactic.FinCases

/-!
# Bell-Wire Structure and Two-Sided Peeling Lemmas

Defines the single-wire folded Bell state factorization predicate `IsCircWire`, proves full-wire
collapse to `c • circTensorVec N` (`eq_smul_circTensorVec_of_forall_isCircWire`), establishes
wire-fixing and Bell-tensor preservation for `adjGateList` (`adjGateList_fixesWire`,
`adjGateList_mulVec_circTensorVec`), and proves the inductive left-peeling and right-peeling
steps (`peel_right_base`, `peel_step_right`, `foldedLayer_peel_left_prefix`) for
`arXiv:2402.19096v1` under standard Lean axioms.

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. 5
  (`sec:discussion`, lines 1444–1466) and Appendix B (`app:proofBtau`, lines 1626–1699).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex
open scoped Kronecker

private abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
private abbrev Cfg (κ : Type*) := κ → Fin 2 × Fin 2
private abbrev Wire (κ : Type*) := Cfg κ → ℂ
private abbrev WireMat (κ : Type*) := Matrix (Cfg κ) (Cfg κ) ℂ

/-! ### Bell-Wire Structure and Peeling Lemmas -/

/-- Predicate asserting that wire vector `v` factors as `circVec` on site `k`. -/
def IsCircWire {κ : Type*} (v : (κ → Fin 2 × Fin 2) → ℂ) (k : κ) : Prop :=
  ∃ w : ({j : κ // j ≠ k} → Fin 2 × Fin 2) → ℂ, ∀ σ, v σ = circVec (σ k) * w (fun j ↦ σ j.1)

lemma isCircWire_def {κ : Type*} (v : (κ → Fin 2 × Fin 2) → ℂ) (k : κ) :
    IsCircWire v k = (∃ w : ({j : κ // j ≠ k} → Fin 2 × Fin 2) → ℂ,
      ∀ σ, v σ = circVec (σ k) * w (fun j ↦ σ j.1)) := by rfl

@[simp]
lemma isCircWire_iff {κ : Type*} {v : (κ → Fin 2 × Fin 2) → ℂ} {k : κ} :
    IsCircWire v k ↔ ∃ w : ({j : κ // j ≠ k} → Fin 2 × Fin 2) → ℂ,
      ∀ σ, v σ = circVec (σ k) * w (fun j ↦ σ j.1) := Iff.rfl

lemma isCircWire_congr {N : ℕ} {v : (Fin N → Fin 2 × Fin 2) → ℂ} {i j : Fin N} (h : i.1 = j.1)
    (hv : IsCircWire v i) : IsCircWire v j := Fin.ext h ▸ hv

lemma isCircWire_smul {κ : Type*} {v : (κ → Fin 2 × Fin 2) → ℂ} {k : κ}
    (c : ℂ) (hv : IsCircWire v k) : IsCircWire (c • v) k :=
  have ⟨w, hw⟩ := hv; ⟨c • w, fun σ ↦ by simp [hw σ]; ring⟩

lemma isCircWire_of_smul_ne_zero {κ : Type*} {v : (κ → Fin 2 × Fin 2) → ℂ}
    {k : κ} {c : ℂ} (hc : c ≠ 0) (hv : IsCircWire (c • v) k) : IsCircWire v k := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using isCircWire_smul c⁻¹ hv

lemma isCircWire_iff_split1 {κ : Type*} [DecidableEq κ] (v : (κ → Fin 2 × Fin 2) → ℂ) (k : κ) :
    IsCircWire v k ↔ ∃ w : ({j : κ // j ≠ k} → Fin 2 × Fin 2) → ℂ,
      ∀ a b, v ((split1Equiv k).symm (a, b)) = circVec a * w b := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun a b ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, fun σ ↦ ?_⟩⟩
  · rw [hw, show (split1Equiv k).symm (a, b) k = a by simp]
    congr 2; funext ⟨j, hj⟩; simp [hj]
  · have h := hw (σ k) (fun j ↦ σ j.1)
    rwa [show (σ k, fun j ↦ σ j.1) = split1Equiv k σ from (split1Equiv_apply k σ).symm,
      (split1Equiv k).symm_apply_apply σ] at h

lemma isCircWire_iff_split2 {κ : Type*} [DecidableEq κ]
    (v : (κ → Fin 2 × Fin 2) → ℂ) {k₁ k₂ : κ} (hk : k₁ ≠ k₂) :
    IsCircWire v k₁ ↔
      ∃ w : ({j : κ // j ≠ k₁ ∧ j ≠ k₂} → Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ,
        ∀ a b γ, v ((split2Equiv hk).symm ((a, b), γ)) = circVec a * w γ b := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun γ b ↦ w fun j ↦ if h2 : j.1 = k₂ then b else γ ⟨j.1, j.2, h2⟩,
      fun a b γ ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨fun f ↦ w (fun j ↦ f ⟨j.1, j.2.1⟩) (f ⟨k₂, hk.symm⟩), fun σ ↦ ?_⟩⟩
  · rw [hw, show (split2Equiv hk).symm ((a, b), γ) k₁ = a by simp]
    congr 2; funext ⟨j, hj⟩; by_cases hj2 : j = k₂ <;> simp [hj, hj2, hk.symm]
  · have h := hw (σ k₁) (σ k₂) (fun j ↦ σ j.1)
    rwa [show ((σ k₁, σ k₂), fun j ↦ σ j.1) = split2Equiv hk σ from
        (split2Equiv_apply hk σ).symm,
      (split2Equiv hk).symm_apply_apply σ] at h

private lemma isCircWire_snd_iff_split2 {κ : Type*} [DecidableEq κ] (v : Wire κ) {k₁ k₂ : κ}
    (hk : k₁ ≠ k₂) : IsCircWire v k₂ ↔
      ∃ w : Cfg {j : κ // j ≠ k₁ ∧ j ≠ k₂} → (Fin 2 × Fin 2) → ℂ,
        ∀ a b γ, v ((split2Equiv hk).symm ((a, b), γ)) = w γ a * circVec b := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun γ a ↦ w fun j ↦ if h1 : j.1 = k₁ then a else γ ⟨j.1, h1, j.2⟩,
      fun a b γ ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨fun f ↦ w (fun j ↦ f ⟨j.1, j.2.2⟩) (f ⟨k₁, hk⟩), fun σ ↦ ?_⟩⟩
  · rw [hw, mul_comm, show (split2Equiv hk).symm ((a, b), γ) k₂ = b by simp [hk.symm]]
    congr 2; funext ⟨j, hj⟩; by_cases hj1 : j = k₁ <;> simp [hj, hj1]
  · have h := hw (σ k₁) (σ k₂) (fun j ↦ σ j.1)
    rw [show ((σ k₁, σ k₂), fun j ↦ σ j.1) = split2Equiv hk σ from
        (split2Equiv_apply hk σ).symm,
      (split2Equiv hk).symm_apply_apply σ, mul_comm] at h; exact h

lemma eq_smul_circTensorVec_of_forall_isCircWire {N : ℕ} {v : (Fin N → Fin 2 × Fin 2) → ℂ}
    (hv : ∀ k : Fin N, IsCircWire v k) : ∃ c : ℂ, v = c • circTensorVec N := by
  classical
  have hstep (k : Fin N) (σ : Cfg (Fin N)) :
      circVec (0, 0) * v σ = circVec (σ k) * v (Function.update σ k (0, 0)) := by
    rcases hv k with ⟨w, hw⟩; rw [hw σ, hw (Function.update σ k (0, 0)), Function.update_self,
      show (fun j : {j : Fin N // j ≠ k} ↦ Function.update σ k (0, 0) j.1) = fun j ↦ σ j.1
        from funext fun ⟨j, hj⟩ ↦ Function.update_of_ne hj _ _]; ring
  have hind (m : ℕ) (hm : m ≤ N) : ∀ σ : Cfg (Fin N), circVec (0, 0) ^ m * v σ =
      (∏ i : Fin m, circVec (σ ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) *
        v (fun j ↦ if j.1 < m then (0, 0) else σ j) := by
    induction m with
    | zero => intro σ; simp
    | succ m ih =>
      intro σ; let k : Fin N := ⟨m, hm⟩
      let σ' : Cfg (Fin N) := fun j ↦ if j.1 < m then (0, 0) else σ j
      have hupd : Function.update σ' k (0, 0) = fun j ↦ if j.1 < m + 1 then (0, 0) else σ j := by
        funext j; by_cases hj : j = k
        · subst hj; simp [k]
        · have : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
          simp only [Function.update_of_ne hj, σ']
          by_cases hlt : j.1 < m <;> simp [hlt, show j.1 < m + 1 ↔ j.1 < m by omega]
      have h2 := hstep k σ'; rw [hupd, show σ' k = σ k by simp [σ', k]] at h2
      rw [pow_succ', mul_assoc, ih (Nat.le_of_lt hm) σ, mul_left_comm, h2, ← mul_assoc,
        Fin.prod_univ_castSucc]; simp [k]
  have hpow : circVec (0, 0) ^ N ≠ 0 := pow_ne_zero N (by simp [circVec_apply])
  refine ⟨v (fun _ ↦ (0, 0)) / circVec (0, 0) ^ N, funext fun σ ↦ ?_⟩
  have hN := hind N le_rfl σ
  rw [show (∏ i : Fin N, circVec (σ ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩)) = circTensorVec N σ by
      rw [circTensorVec_apply],
    show (fun j : Fin N ↦ if j.1 < N then ((0, 0) : Fin 2 × Fin 2) else σ j) = fun _ ↦ (0, 0)
      from funext fun j ↦ ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h)] at hN
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hpow]; linear_combination hN

private lemma foldedTwoQubitGate_mulVec_circVec_pair {U : M4} (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    foldedTwoQubitGate U *ᵥ (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
        circVec p.1 * circVec p.2) = fun p ↦ circVec p.1 * circVec p.2 := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  have h1 := congr_fun (congr_fun (unitary_mul_ct hU) (a₁, b₁)) (a₂, b₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.ext_iff] at h1
  have hsum (x : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ) : (∑ c₁ : Fin 2, ∑ c₂ : Fin 2, ∑ d₁ : Fin 2,
      ∑ d₂ : Fin 2, x (c₁, c₂) (d₁, d₂) * ((if c₁ = c₂ then (1 / (Real.sqrt 2 : ℂ)) else 0) *
        (if d₁ = d₂ then (1 / (Real.sqrt 2 : ℂ)) else 0))) =
      (1 / 2 : ℂ) * ∑ c₁ : Fin 2, ∑ d₁ : Fin 2, x (c₁, c₁) (d₁, d₁) := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_div, zero_ne_one, mul_zero,
      add_zero, one_ne_zero, zero_add, zero_mul, inv_sqrt_two_sq]; ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, foldedTwoQubitGate_apply,
    circVec_apply]
  rw [hsum (fun c d ↦ U (a₁, b₁) (c.1, d.1) * star (U (a₂, b₂) (c.2, d.2)))]; dsimp only; rw [h1]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, inv_sqrt_two_sq.symm]

private lemma isCircWire_of_fixesWire {κ : Type*} [Fintype κ] [DecidableEq κ] {M : WireMat κ}
    {s : κ} (hfix : FixesWire M s) {v : Wire κ} (hv : IsCircWire v s) : IsCircWire (M *ᵥ v) s := by
  rcases fixesWire_iff.mp hfix with ⟨B, rfl⟩; rcases (isCircWire_iff_split1 v s).mp hv with ⟨w, hw⟩
  refine (isCircWire_iff_split1 _ s).mpr ⟨B *ᵥ w, fun a b ↦ ?_⟩
  rw [kronReindex_one_right_mulVec,
    show (fun b' ↦ v ((split1Equiv s).symm (a, b'))) = circVec a • w from funext fun b' ↦ hw a b',
    Matrix.mulVec_smul]; rfl

private lemma isCircWire_of_fixesWire_norm_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : WireMat κ} {s : κ} (hfix : FixesWire M s) (hM : IsContraction M) {x : Wire κ}
    (heq : normSq (M *ᵥ x) = normSq x) (hcirc : IsCircWire (M *ᵥ x) s) : IsCircWire x s := by
  rcases fixesWire_iff.mp hfix with ⟨B, rfl⟩
  rcases (isCircWire_iff_split1 _ s).mp hcirc with ⟨w, hw⟩
  let c : Wire {j : κ // j ≠ s} :=
    fun β ↦ ∑ a : Fin 2 × Fin 2, star (circVec a) * x ((split1Equiv s).symm (a, β))
  let x_para : Wire κ := fun σ ↦ circVec (σ s) * c (fun j ↦ σ j.1)
  let x_perp : Wire κ := x - x_para
  have hxp (a β) : x_para ((split1Equiv s).symm (a, β)) = circVec a * c β := by
    simp [x_para, fun j : {j : κ // j ≠ s} ↦ j.2]
  have hBc : B *ᵥ c = w := funext fun β ↦ by
    have hlin : (B *ᵥ c) β =
        ∑ a, star (circVec a) * (B *ᵥ fun β' ↦ x ((split1Equiv s).symm (a, β'))) β := by
      simp only [Matrix.mulVec, dotProduct, c, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hlin, show ∀ a, (B *ᵥ fun β' ↦ x ((split1Equiv s).symm (a, β'))) β = circVec a * w β
      from fun a ↦ by simpa only [kronReindex_one_right_mulVec] using hw a β, ← mul_assoc,
      ← Finset.sum_mul, show ∑ a, star (circVec a) * circVec a = star circVec ⬝ᵥ circVec from rfl,
      star_circVec_dotProduct_circVec, one_mul]
  have hMp : kronReindex (split1Equiv s) 1 B *ᵥ x_perp = 0 := funext fun σ ↦ by
    rw [← (split1Equiv s).symm_apply_apply σ, kronReindex_one_right_mulVec,
      show (fun β' ↦ x_perp ((split1Equiv s).symm ((split1Equiv s σ).1, β'))) = (fun β' ↦
        x ((split1Equiv s).symm ((split1Equiv s σ).1, β'))) - circVec (split1Equiv s σ).1 • c from
        funext fun β' ↦ by simp [x_perp, hxp], Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBc, ← kronReindex_one_right_mulVec, hw, sub_self,
      Pi.zero_apply]
  have horth : star x_para ⬝ᵥ x_perp = 0 := by
    rw [dotProduct, ← (split1Equiv s).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hsub (a) : star x_para ((split1Equiv s).symm (a, β)) *
        x_perp ((split1Equiv s).symm (a, β)) =
        star (c β) * (star (circVec a) * x ((split1Equiv s).symm (a, β))) -
          star (c β) * c β * (star (circVec a) * circVec a) := by
      simp only [Pi.star_apply, x_perp, Pi.sub_apply, hxp, star_mul]; ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change star (c β) * c β - star (c β) * c β * (star circVec ⬝ᵥ circVec) = 0
    rw [star_circVec_dotProduct_circVec, mul_one, sub_self]
  have horth' : star x_perp ⬝ᵥ x_para = 0 := by
    rw [← star_zero, ← horth]; simp [dotProduct, star_sum, star_mul, mul_comm]
  have hpy : normSq x = normSq x_para + normSq x_perp := by
    simp only [normSq_def]
    rw [show star x ⬝ᵥ x = star x_para ⬝ᵥ x_para + star x_perp ⬝ᵥ x_perp by
      conv_lhs => rw [show x = x_para + x_perp from (add_sub_cancel _ _).symm]
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth']; ring,
      Complex.add_re]
  have hle : normSq x_para + normSq x_perp ≤ normSq x_para := by
    rw [← hpy, ← heq, show x = x_para + x_perp from (add_sub_cancel _ _).symm, Matrix.mulVec_add,
      hMp, add_zero]; exact hM x_para
  exact ⟨c, fun σ ↦ by rw [sub_eq_zero.mp ((dotProduct_star_self_re_eq_zero_iff x_perp).mp
    (le_antisymm (by linarith) (dotProduct_star_self_nonneg x_perp)))]⟩

private lemma isCircWire_of_lift1_norm_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ) {A : M4}
    (hAle : IsContraction A) (hAimp : ∀ {v}, normSq (A *ᵥ v) = normSq v → ∃ c : ℂ, v = c • circVec)
    {x : Wire κ} (hnorm : normSq (lift1 s A *ᵥ x) = normSq x) : IsCircWire x s := by
  rw [dotProduct_star_reindex_prod (split1Equiv s),
    dotProduct_star_reindex_prod (split1Equiv s) x] at hnorm
  simp_rw [show ∀ b, (fun a ↦ (lift1 s A *ᵥ x) ((split1Equiv s).symm (a, b))) = A *ᵥ fun a ↦
    x ((split1Equiv s).symm (a, b)) from fun b ↦ funext fun a ↦ by
      rw [lift1_def, kronReindex_one_left_mulVec]] at hnorm
  choose c hc using fun b ↦ hAimp (eq_of_sum_le_of_sum_eq (fun b' ↦ hAle _) hnorm b)
  exact (isCircWire_iff_split1 x s).mpr
    ⟨c, fun a b ↦ by simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun (hc b) a⟩

lemma isCircWire_lift1_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (s : κ)
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hA : A *ᵥ circVec = circVec)
    {x : (κ → Fin 2 × Fin 2) → ℂ} (hx : IsCircWire x s) : lift1 s A *ᵥ x = x := by
  rcases (isCircWire_iff_split1 x s).mp hx with ⟨w, hw⟩; funext σ
  rw [← (split1Equiv s).symm_apply_apply σ, lift1_def, kronReindex_one_left_mulVec,
    show (fun a ↦ x ((split1Equiv s).symm (a, (split1Equiv s σ).2))) =
      w (split1Equiv s σ).2 • circVec from funext fun a ↦ by rw [hw a]; simp [mul_comm],
    Matrix.mulVec_smul, hA]
  simpa [mul_comm] using (hw (split1Equiv s σ).1 (split1Equiv s σ).2).symm

lemma isCircWire_circTensorVec (N : ℕ) (k : Fin N) : IsCircWire (circTensorVec N) k := by
  classical
  refine ⟨fun f ↦ ∏ j : {j : Fin N // j ≠ k}, circVec (f j), fun σ ↦ ?_⟩
  rw [circTensorVec_apply, ← Finset.mul_prod_erase Finset.univ (fun j : Fin N ↦ circVec (σ j))
    (Finset.mem_univ k)]
  congr 1; exact Finset.prod_subtype (Finset.univ.erase k) (fun _ ↦ by simp) fun j ↦ circVec (σ j)

private lemma lift2_mulVec_circTensorVec {N : ℕ} {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂) {U : M4}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    lift2 hk (foldedTwoQubitGate U) *ᵥ circTensorVec N = circTensorVec N := by
  classical
  funext σ; rw [← (split2Equiv hk).symm_apply_apply σ, lift2_def, kronReindex_one_left_mulVec]
  have hprod (a b : Fin 2 × Fin 2) (γ : Cfg {j : Fin N // j ≠ k₁ ∧ j ≠ k₂}) :
      circTensorVec N ((split2Equiv hk).symm ((a, b), γ)) =
        (circVec a * circVec b) * ∏ j, circVec (γ j) := by
    rw [circTensorVec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase (Finset.univ.erase k₁) _ (Finset.mem_erase.mpr
        ⟨hk.symm, Finset.mem_univ k₂⟩), show (split2Equiv hk).symm ((a, b), γ) k₁ = a by simp,
      show (split2Equiv hk).symm ((a, b), γ) k₂ = b by simp [hk.symm], ← mul_assoc]
    congr 1; rw [← Finset.prod_coe_sort ((Finset.univ.erase k₁).erase k₂)]
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight (fun j ↦ by
      simp [Finset.mem_erase, and_comm])) _ _ fun ⟨j, hj⟩ ↦ ?_
    have hj' : j ≠ k₁ ∧ j ≠ k₂ := by simpa [Finset.mem_erase, and_comm] using hj
    simp [hj'.1, hj'.2]; rfl
  rw [show (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circTensorVec N
        ((split2Equiv hk).symm (p, (split2Equiv hk σ).2))) =
        (∏ j, circVec ((split2Equiv hk σ).2 j)) •
        fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ circVec p.1 * circVec p.2 from
      funext fun ⟨a, b⟩ ↦ by rw [Pi.smul_apply, smul_eq_mul, hprod]; ring,
    Matrix.mulVec_smul, foldedTwoQubitGate_mulVec_circVec_pair hU, Pi.smul_apply, smul_eq_mul,
    mul_comm, ← hprod]

lemma adjGateList_fixesWire (n : ℕ) {N : ℕ} (off : ℕ) (hN : off + 2 * (n - 1) ≤ N)
    (U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    {s : Fin N} (hs : s.1 < off ∨ off + 2 * (n - 1) ≤ s.1) :
    FixesWire (adjGateList n off hN U) s := by
  rw [adjGateList_def]
  exact list_ofFn_fixesWire _ s fun _ ↦
    fixesWire_lift2 _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) _

lemma adjGateList_mulVec_circTensorVec (n : ℕ) {N : ℕ} (off : ℕ)
    (hN : off + 2 * (n - 1) ≤ N) {U : Fin (n - 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    adjGateList n off hN U *ᵥ circTensorVec N = circTensorVec N := by
  have hprod : ∀ (m : ℕ) (f : Fin m → WireMat (Fin N)),
      (∀ c, f c *ᵥ circTensorVec N = circTensorVec N) →
      (List.ofFn f).prod *ᵥ circTensorVec N = circTensorVec N := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec,
        ih (fun c ↦ f c.succ) (fun c ↦ hf c.succ), hf 0]
  rw [adjGateList_def]
  exact hprod _ _ fun c ↦ lift2_mulVec_circTensorVec _ (hU c)

private lemma peel_left_base {κ : Type*} [Fintype κ] [DecidableEq κ] (s₀ : κ) {U : M4}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (hno : ¬ SatisfiesLeftCondition U) (L : WireMat κ)
    (hL_fix : FixesWire L s₀) (hL_norm : IsIsometry L) {v w : Wire κ} {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hVw : lift1 s₀ (leftBoundaryMat U) *ᵥ (L *ᵥ w) = μ • v) (hw_norm : normSq w = normSq v) :
    IsCircWire v s₀ ∧ IsCircWire w s₀ := by
  have hLw := isCircWire_of_lift1_norm_eq s₀ (leftBoundaryMat_norm_sq_le hU)
    (fun he ↦ leftBoundaryMat_norm_eq_implies hU hno he)
    (by rw [hVw, normSq_smul, hμ, one_pow, one_mul, hL_norm, hw_norm])
  have hμv : μ • v = L *ᵥ w := by
    rw [← hVw, isCircWire_lift1_mulVec s₀ (leftBoundaryMat_mulVec_circVec hU).1 hLw]
  exact ⟨isCircWire_of_smul_ne_zero (fun h ↦ by simp [h] at hμ) (hμv ▸ hLw),
    isCircWire_of_fixesWire_norm_eq hL_fix (fun z ↦ (hL_norm z).le) (hL_norm w) hLw⟩

lemma peel_right_base {κ : Type*} [Fintype κ] [DecidableEq κ] (sL : κ)
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hno : ¬ SatisfiesRightCondition U)
    (L : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ)
    (hL_fix : FixesWire L sL) (hL_norm : IsIsometry L)
    {v w : (κ → Fin 2 × Fin 2) → ℂ}
    (hWv : L *ᵥ (lift1 sL (rightBoundaryMat U) *ᵥ v) = w) (hw_norm : normSq w = normSq v) :
    IsCircWire v sL ∧ IsCircWire w sL := by
  have hvL := isCircWire_of_lift1_norm_eq sL (rightBoundaryMat_norm_sq_le hU)
    (fun he ↦ rightBoundaryMat_norm_eq_implies hU hno he) (by rw [← hL_norm, hWv, hw_norm])
  exact ⟨hvL, (by rw [← hWv, isCircWire_lift1_mulVec sL (rightBoundaryMat_mulVec_circVec hU).1 hvL]
    : w = L *ᵥ v) ▸ isCircWire_of_fixesWire hL_fix hvL⟩

private lemma peel_step_left {κ : Type*} [Fintype κ] [DecidableEq κ] {s t : κ} (hst : s ≠ t)
    {U : M4} (hU : U ∈ Matrix.unitaryGroup _ ℂ) (hno : ¬ SatisfiesLeftCondition U)
    (Layer R : WireMat κ) (hfac : Layer = lift2 hst (foldedTwoQubitGate U) * R)
    (hRs : FixesWire R s) (hRt : FixesWire R t) (hR_le : IsContraction R) {x y : Wire κ} {c : ℂ}
    (hc : ‖c‖ = 1) (hact : Layer *ᵥ x = c • y) (hnorm : normSq x = normSq y)
    (hx : IsCircWire x s) (hy : IsCircWire y s) : IsCircWire x t ∧ IsCircWire y t := by
  let y' := c • y; let x' := R *ᵥ x
  have hy' : y' = lift2 hst (foldedTwoQubitGate U) *ᵥ x' := by
    rw [Matrix.mulVec_mulVec, ← hfac, hact]
  have hnorm' : normSq y' = normSq x := by rw [normSq_smul, hc, one_pow, one_mul, hnorm]
  rcases (isCircWire_iff_split2 x' hst).mp (isCircWire_of_fixesWire hRs hx) with ⟨w, hw⟩
  rcases (isCircWire_iff_split2 y' hst).mp (isCircWire_smul c hy) with ⟨w_y, hw_y⟩
  have hw_eq (γ) : w_y γ = leftBoundaryMat U *ᵥ w γ := funext fun b ↦ by
    have hsum_y : ∑ a : Fin 2 × Fin 2, star (circVec a) * y' ((split2Equiv hst).symm ((a, b), γ)) =
        w_y γ b := by
      simp_rw [hw_y _ b γ, ← mul_assoc, ← Finset.sum_mul]
      rw [show ∑ a, star (circVec a) * circVec a = star circVec ⬝ᵥ circVec from rfl,
        star_circVec_dotProduct_circVec, one_mul]
    rw [← hsum_y, ← foldedTwoQubitGate_bell_contract_left U (w γ) b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hy', lift2_def, kronReindex_one_left_mulVec]; congr 2; ext1 ⟨a', b'⟩; exact hw a' b' γ
  have hnorm_x' : normSq x' = normSq x := by
    have hdot := normSq_unitary
      (lift2_mem_unitaryGroup hst (foldedTwoQubitGate_mem_unitaryGroup hU)) x'
    rw [← hy', hnorm'] at hdot; exact hdot.symm
  have hsum_w {z : Wire κ} {wz : Cfg {j : κ // j ≠ s ∧ j ≠ t} → (Fin 2 × Fin 2) → ℂ}
      (hz : ∀ a b γ, z ((split2Equiv hst).symm ((a, b), γ)) = circVec a * wz γ b) :
      normSq z = ∑ γ, normSq (wz γ) := by
    rw [dotProduct_star_reindex_prod (split2Equiv hst)]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [normSq_def]
      rw [show (fun p ↦ z ((split2Equiv hst).symm (p, γ))) = fun p ↦ circVec p.1 * wz γ p.2
          from funext fun ⟨a, b⟩ ↦ hz a b γ,
        dotProduct_star_prod_mul, star_circVec_dotProduct_circVec, one_mul]
  have hsum_eq : ∑ γ, normSq (leftBoundaryMat U *ᵥ w γ) = ∑ γ, normSq (w γ) := by
    have h1 := hsum_w hw_y; simp_rw [hw_eq] at h1; rw [← h1, ← hsum_w hw, hnorm', hnorm_x']
  choose d hd using fun γ ↦ leftBoundaryMat_norm_eq_implies hU hno
    (eq_of_sum_le_of_sum_eq (fun γ' ↦ leftBoundaryMat_norm_sq_le hU (w γ')) hsum_eq γ)
  have hyt' : IsCircWire y' t := (isCircWire_snd_iff_split2 y' hst).mpr
    ⟨fun γ a ↦ circVec a * d γ, fun a b γ ↦ by
      rw [hw_y a b γ, hw_eq γ, hd γ, Matrix.mulVec_smul, (leftBoundaryMat_mulVec_circVec hU).1]
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨isCircWire_of_fixesWire_norm_eq hRt hR_le hnorm_x' ((isCircWire_snd_iff_split2 x' hst).mpr
      ⟨fun γ a ↦ circVec a * d γ, fun a b γ ↦ by
        rw [hw a b γ, hd γ]; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩),
    isCircWire_of_smul_ne_zero (fun h ↦ by simp [h] at hc) hyt'⟩

lemma peel_step_right {κ : Type*} [Fintype κ] [DecidableEq κ] {s t : κ} (hst : s ≠ t)
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hno : ¬ SatisfiesRightCondition U)
    (Layer R : Matrix (κ → Fin 2 × Fin 2) (κ → Fin 2 × Fin 2) ℂ)
    (hfac : Layer = lift2 hst (foldedTwoQubitGate U) * R)
    (hRs : FixesWire R s) (hRt : FixesWire R t) (hR_le : IsContraction R)
    {x y : (κ → Fin 2 × Fin 2) → ℂ} {c : ℂ}
    (hc : ‖c‖ = 1) (hact : Layer *ᵥ x = c • y) (hnorm : normSq x = normSq y)
    (hx : IsCircWire x t) (hy : IsCircWire y t) : IsCircWire x s ∧ IsCircWire y s := by
  have hsym : lift2 hst (foldedTwoQubitGate U) =
      lift2 hst.symm (foldedTwoQubitGate (swapMat * U * swapMat)) := by
    ext σ ρ; simp only [lift2_apply, foldedTwoQubitGate_apply_prod, swapMat_mul_mul_swapMat_apply]
    congr 2; simp only [eq_iff_iff]
    exact ⟨fun h j h1 h2 ↦ h j h2 h1, fun h j h1 h2 ↦ h j h2 h1⟩
  exact peel_step_left hst.symm (swapMat_conj_mem_unitaryGroup hU)
    ((not_congr (satisfiesRightCondition_iff_left_swap U)).mp hno) Layer R
    (hfac.trans (by rw [hsym])) hRt hRs hR_le hc hact hnorm hx hy

lemma foldedLayer_peel_left_prefix {n N : ℕ} (hn : 0 < n) (hN : 2 * n - 1 ≤ N)
    {V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hW : ∀ c, W c ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (V_layer W_layer T_V T_W :
      Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ)
    (hTV_unit : T_V ∈ Matrix.unitaryGroup (Fin N → Fin 2 × Fin 2) ℂ)
    (hTV_fix : ∀ s : Fin N, s.1 < 2 * n - 1 → FixesWire T_V s)
    (hTW_fix : ∀ s : Fin N, s.1 < 2 * n - 2 → FixesWire T_W s) (hTW_le : IsContraction T_W)
    (hV_fac : V_layer = lift1 ⟨0, by omega⟩ (leftBoundaryMat (V ⟨0, hn⟩)) *
      adjGateList n 1 (by omega) (fun c ↦ V ⟨c.1 + 1, by omega⟩) * T_V)
    (hW_fac : W_layer = adjGateList n 0 (by omega) (fun c ↦ W ⟨c.1, by omega⟩) * T_W)
    {v w : (Fin N → Fin 2 × Fin 2) → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1) (hWv : W_layer *ᵥ v = w)
    (hVw : V_layer *ᵥ w = μ • v) (hw_norm : normSq w = normSq v)
    (B : ℕ) (hB : B ≤ 2 * n - 1) (hno_V0 : 0 < B → ¬ SatisfiesLeftCondition (V ⟨0, hn⟩))
    (hno_W : ∀ (k : ℕ) (_ : k + 1 < B), k % 2 = 0 → ¬ SatisfiesLeftCondition (W ⟨k / 2, by omega⟩))
    (hno_V : ∀ (k : ℕ) (_ : k + 1 < B), k % 2 ≠ 0 →
      ¬ SatisfiesLeftCondition (V ⟨k / 2 + 1, by omega⟩)) :
    ∀ (k : ℕ) (_ : k < B), IsCircWire v ⟨k, by omega⟩ ∧ IsCircWire w ⟨k, by omega⟩ := by
  intro k hk; induction k with
  | zero =>
    let s₀ : Fin N := ⟨0, by omega⟩
    let LV := adjGateList n (N := N) 1 (by omega) fun c ↦ V ⟨c.1 + 1, by omega⟩
    exact peel_left_base s₀ (hV ⟨0, hn⟩) (hno_V0 hk) (LV * T_V)
      (fixesWire_mul (adjGateList_fixesWire n 1 (by omega) _ (.inl (by dsimp [s₀]; omega)))
        (hTV_fix s₀ (by dsimp [s₀]; omega)))
      (normSq_unitary ((Matrix.unitaryGroup (Cfg (Fin N)) ℂ).mul_mem
        (adjGateList_unitary n 1 (by omega) fun c ↦ hV _) hTV_unit))
      hμ (by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hV_fac, hVw]) hw_norm
  | succ k ih =>
    obtain ⟨hv_k, hw_k⟩ := ih (by omega); let c : Fin (n - 1) := ⟨k / 2, by omega⟩
    by_cases hpar : k % 2 = 0
    · obtain ⟨R, hWeq, hRp, hRq, hRle⟩ := foldedLayerW_extract_aux hN hW T_W hTW_fix hTW_le c
      have hstep := peel_step_left _ (hW ⟨c.1, by omega⟩) (hno_W k hk hpar) W_layer R
        (hW_fac.trans hWeq) hRp hRq hRle (c := 1) (by norm_num) (by simp [hWv]) hw_norm.symm
        (isCircWire_congr (by dsimp [c]; omega) hv_k)
        (isCircWire_congr (by dsimp [c]; omega) hw_k)
      exact ⟨isCircWire_congr (by dsimp [c]; omega) hstep.1,
        isCircWire_congr (by dsimp [c]; omega) hstep.2⟩
    · obtain ⟨R0, hVeq, hRp, hRq, hRle⟩ := foldedLayerV_extract_aux hn hN hV c
      have hstep := peel_step_left _ (hV ⟨c.1 + 1, by omega⟩) (hno_V k hk hpar) V_layer (R0 * T_V)
        (by rw [hV_fac, hVeq, Matrix.mul_assoc]) (fixesWire_mul hRp (hTV_fix _ (by dsimp; omega)))
        (fixesWire_mul hRq (hTV_fix _ (by dsimp; omega))) (mulVec_contraction_mul hRle
          (fun z ↦ (normSq_unitary hTV_unit z).le)) hμ hVw hw_norm
        (isCircWire_congr (by dsimp [c]; omega) hw_k)
        (isCircWire_congr (by dsimp [c]; omega) hv_k)
      exact ⟨isCircWire_congr (by dsimp [c]; omega) hstep.2,
        isCircWire_congr (by dsimp [c]; omega) hstep.1⟩

end Papers.arxiv_2402_19096
