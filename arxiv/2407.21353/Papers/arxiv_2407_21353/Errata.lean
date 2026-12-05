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
import Mathlib.Tactic

/-!
# Counterexamples and Exact Statements for Section 3.1

Formalizes counterexamples on genuine minimal-model Kac indices and fundamental-domain operators
together with the exact statements for three minor local discrepancies in Section 3.1
of Tanaka--Nakayama (`arXiv:2407.21353v1`, `minimalmodelRGflow.tex:292`, `:318`, `:323`).

## Main declarations

- `Papers.arxiv_2407_21353.erratum_292_lambda_lower_bound`: literal `Λ` omission of
  `|2k + 1 - σ|` at `minimalmodelRGflow.tex:292` refuted in `M(4, 3)`.
- `Papers.arxiv_2407_21353.erratum_318_qdim_mod_q`: claim at `minimalmodelRGflow.tex:318`
  refuted by `M(3, 4)`, `M(5, 4)`, and `M(7, 4)`.
- `Papers.arxiv_2407_21353.erratum_323_fusion_delta_mn`: claim `N_{(s,m)(t,n)}^{(r,1)} =
  δ_{mn} N_{(s,1)(t,1)}^{(r,1)}` at `minimalmodelRGflow.tex:323` refuted in `M(3, 4)` and inside
  the fundamental domain of `M(7, 4)`.
- `Papers.arxiv_2407_21353.erratum_292_sharp_repair`,
  `Papers.arxiv_2407_21353.erratum_318_sharp_repair`,
  `Papers.arxiv_2407_21353.erratum_323_sharp_repair`: verified exact replacements used in the
  downstream formalization.
-/

public section

namespace Papers.arxiv_2407_21353

/-! ### Item 1: `minimalmodelRGflow.tex:292` (Missing Lower Bound in $\Lambda$) -/

/-- Counterexample to the literal definition of $\Lambda$ at `minimalmodelRGflow.tex:292`
(omitting `|2k + 1 - σ|`): in $\mathcal{M}(4, 3)$ (`k = 1`, `q = 3`, `I = 1`, coprime `(4, 3)`),
taking `(ρ, σ) = (1, 1)` and `l = 1` satisfies the literal `1 ≤ l ≤ min ...` and parity
conditions at line 292, yet `su2Channel 4 3 1 1 = 0`, `l ∉ lambdaRange 1 3 1 1`, and the
fusion multiplicity `N_{(1,3)(1,1)}^{(1,1)}` vanishes. -/
theorem erratum_292_lambda_lower_bound :
    let k := 1
    let q := 3
    let I := 1
    let p := k * q + I
    let σ := 1
    let l := 1
    Nat.Coprime p q ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 * k + 1 < p ∧
      (1 ≤ l ∧ l ≤ min (2 * k + σ) (2 * p - 2 - 2 * k - σ) ∧ (l + σ) % 2 = 0) ∧
      l ∉ lambdaRange k q I σ ∧
      su2Channel p (2 * k + 1) σ l = 0 ∧
      fusionCoeff (Primary.firstCol (p := p) (q := q) (by decide) (2 * k + 1)
          (by decide) (by decide))
        (Primary.mk ⟨1, σ, by decide, by decide, by decide, by decide⟩)
        (Primary.mk ⟨1, l, by decide, by decide, by decide, by decide⟩) = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro hl
    rw [mem_lambdaRange_iff] at hl
    omega
  · rw [su2Channel_def]; decide
  · by_contra hne
    have h0 := (fusionCoeff_firstCol_odd_mk (k := 1) (q := 3) (I := 1)
      (by decide) (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
      (Primary.mk ⟨1, 1, by decide, by decide, by decide, by decide⟩)).mp hne
    rcases h0 with ⟨l, hl, heq⟩
    rw [mem_lambdaRange_iff] at hl
    rw [Primary.mk_eq_iff] at heq
    rcases heq with h | h
    · have hs := congrArg KacIdx.s h; dsimp at hs; omega
    · have hr := congrArg KacIdx.r h; simp only [KacIdx.flip_r] at hr; omega

/-- Sharp repair for `minimalmodelRGflow.tex:292`: restoring `1 + |2k + 1 - σ| ≤ l` (as written
in the line 288 sum) characterizes `N_{(1, 2k+1)(ρ, σ)}^{(ρ, l)} ≠ 0`. -/
theorem erratum_292_sharp_repair {k q I : ℕ} (hq : 2 ≤ q) (hk : 2 * k + 1 < k * q + I)
    (ρ σ : ℕ) (hρ1 : 1 ≤ ρ) (hρq : ρ < q) (hσ1 : 1 ≤ σ) (hσp : σ < k * q + I)
    (c : Primary (k * q + I) q) :
    fusionCoeff (Primary.firstCol (p := k * q + I) hq (2 * k + 1) (by omega) hk)
        (Primary.mk ⟨ρ, σ, hρ1, hρq, hσ1, hσp⟩) c ≠ 0 ↔
      ∃ (l : ℕ) (hl : l ∈ lambdaRange k q I σ), c = Primary.mk ⟨ρ, l, hρ1, hρq,
        (lambdaRange_bounds hl).1, (lambdaRange_bounds hl).2⟩ :=
  fusionCoeff_firstCol_odd_mk hq hk ρ σ hρ1 hρq hσ1 hσp c

/-! ### Item 2: `minimalmodelRGflow.tex:318` ($d_{(2, 1)}$ Periodicity mod $q$ vs $2q$) -/

/-- Counterexample to the claim at `minimalmodelRGflow.tex:318` that `$d_{(2,1)}$ takes a distinct
value for different $p$ ($\mathrm{mod}\ q$), given $q$`: at `q = 4`, `(3, 4)`, `(5, 4)`, and
`(7, 4)` all satisfy coprimality and `2 ≤ p, q`, yet `3 % 4 ≠ 5 % 4` while
`d_{(2,1)}(3, 4) = d_{(2,1)}(5, 4)`, and `3 % 4 = 7 % 4` while
`d_{(2,1)}(3, 4) ≠ d_{(2,1)}(7, 4)`. -/
theorem erratum_318_qdim_mod_q :
    Nat.Coprime 3 4 ∧ Nat.Coprime 5 4 ∧ Nat.Coprime 7 4 ∧
      3 % 4 ≠ 5 % 4 ∧
      qdim (p := 3) (q := 4) (by decide) (by decide)
          (Primary.firstRow (by decide) 2 (by decide) (by decide)) =
        qdim (p := 5) (q := 4) (by decide) (by decide)
          (Primary.firstRow (by decide) 2 (by decide) (by decide)) ∧
      3 % 4 = 7 % 4 ∧
      qdim (p := 3) (q := 4) (by decide) (by decide)
          (Primary.firstRow (by decide) 2 (by decide) (by decide)) ≠
        qdim (p := 7) (q := 4) (by decide) (by decide)
          (Primary.firstRow (by decide) 2 (by decide) (by decide)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rw [qdim_two_one_eq_iff (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [ne_eq, qdim_two_one_eq_iff (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Sharp repair for `minimalmodelRGflow.tex:318`: `$d_{(2,1)}$` depends on `±p (mod 2q)`, giving
exact coincidence iff `p₁ ≡ ±p₂ (mod 2q)` and separating the `Nat.totient q` RG flow classes. -/
theorem erratum_318_sharp_repair {p₁ p₂ q : ℕ} (hq : 3 ≤ q) (hp1 : 2 ≤ p₁) (hp2 : 2 ≤ p₂)
    (hc1 : Nat.Coprime p₁ q) (hc2 : Nat.Coprime p₂ q) :
    qdim hp1 (by omega) (Primary.firstRow hp1 2 (by omega) hq) =
        qdim hp2 (by omega) (Primary.firstRow hp2 2 (by omega) hq) ↔
      p₁ % (2 * q) = p₂ % (2 * q) ∨ p₁ % (2 * q) + p₂ % (2 * q) = 2 * q :=
  qdim_two_one_eq_iff hq hp1 hp2 hc1 hc2

/-! ### Item 3: `minimalmodelRGflow.tex:323` (Kac-Reflection Term in $N_{(s,m)(t,n)}^{(r,1)}$) -/

/-- Counterexample to the claim at `minimalmodelRGflow.tex:323` that
`$N_{(s,m)(t,n)}^{(r,1)} = \delta_{mn} N_{(s,1)(t,1)}^{(r,1)}$` (non-zero only when `m = n`):
both in $\mathcal{M}(3, 4)$ on `(1, 1)` and `(2, 2)`, and even on two operators `(2, 2)` and
`(1, 5)` strictly inside the fundamental domain $\Gamma$ of $\mathcal{M}(7, 4)$, we have `m ≠ n`
yet `N_{(s,m)(t,n)}^{(2,1)} = 1 ≠ 0` while `\delta_{mn} N_{(s,1)(t,1)}^{(2,1)} = 0`. -/
theorem erratum_323_fusion_delta_mn :
    let x3 : KacIdx 3 4 := ⟨1, 1, by decide, by decide, by decide, by decide⟩
    let y3 : KacIdx 3 4 := ⟨2, 2, by decide, by decide, by decide, by decide⟩
    let x7 : KacIdx 7 4 := ⟨2, 2, by decide, by decide, by decide, by decide⟩
    let y7 : KacIdx 7 4 := ⟨1, 5, by decide, by decide, by decide, by decide⟩
    (Nat.Coprime 3 4 ∧ x3.s ≠ y3.s ∧
      fusionCoeff (Primary.mk x3) (Primary.mk y3)
        (Primary.firstRow (p := 3) (q := 4) (by decide) 2 (by decide) (by decide)) = 1) ∧
    (Nat.Coprime 7 4 ∧ IsFundDomain 7 4 x7 ∧ IsFundDomain 7 4 y7 ∧ x7.s ≠ y7.s ∧
      fusionCoeff (Primary.mk x7) (Primary.mk y7)
        (Primary.firstRow (p := 7) (q := 4) (by decide) 2 (by decide) (by decide)) = 1 ∧
      (if x7.s = y7.s then 1 else 0) * fusionCoeff
        (Primary.mk ⟨x7.r, 1, by decide, by decide, by decide, by decide⟩)
        (Primary.mk ⟨y7.r, 1, by decide, by decide, by decide, by decide⟩)
        (Primary.firstRow (p := 7) (q := 4) (by decide) 2 (by decide) (by decide)) = 0) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, ?_, ?_, by decide, ?_, ?_⟩⟩
  · rw [fusionCoeff_mk_firstRow (by decide) (by decide)]; decide
  · rw [isFundDomain_iff]; decide
  · rw [isFundDomain_iff]; decide
  · rw [fusionCoeff_mk_firstRow (by decide) (by decide)]; decide
  · simp

/-- Sharp repair for `minimalmodelRGflow.tex:323`: including the Kac-flipped channel `m + n = p`
with `su2Channel q s t (q - r)` gives the exact fusion multiplicity, while leaving spin-content
sets unchanged since `kacWeight` is invariant under `(t, p - m) ~ (q - t, m)`. -/
theorem erratum_323_sharp_repair {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (s m t n r : ℕ) (hs1 : 1 ≤ s) (hsq : s < q) (hm1 : 1 ≤ m) (hmp : m < p)
    (ht1 : 1 ≤ t) (htq : t < q) (hn1 : 1 ≤ n) (hnp : n < p) (hr1 : 1 ≤ r) (hrq : r < q) :
    fusionCoeff (Primary.mk ⟨s, m, hs1, hsq, hm1, hmp⟩)
        (Primary.mk ⟨t, n, ht1, htq, hn1, hnp⟩) (Primary.firstRow hp r hr1 hrq) =
      (if m = n then su2Channel q s t r else 0) +
        (if m + n = p then su2Channel q s t (q - r) else 0) :=
  fusionCoeff_mk_firstRow hp hq s m t n r hs1 hsq hm1 hmp ht1 htq hn1 hnp hr1 hrq

/-- Why the omitted `m + n = p` channel leaves defect spin contents intact: replacing `(t, p - m)`
with `(q - t, m)` preserves both conformal weight and the `SU(2)_{q - 2}` channel to `r`. -/
theorem erratum_323_flipped_channel_weight {p q t m r : ℕ} (hm1 : 1 ≤ m) (hmp : m < p)
    (ht1 : 1 ≤ t) (htq : t < q) (hr1 : 1 ≤ r) (hrq : r < q) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s < q) :
    kacWeight p q t (p - m) = kacWeight p q (q - t) m ∧
      su2Channel q s t (q - r) = su2Channel q s (q - t) r := by
  let y : KacIdx p q := ⟨t, p - m, ht1, htq, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · simpa [y, KacIdx.flip_r, KacIdx.flip_s, show p - (p - m) = m by omega] using
      (kacWeight_flip y).symm
  · have h := su2Channel_flip_left_right (q := q) t s (q - r) ht1 htq hs1 hsq
      (by omega) (by omega)
    rw [su2Channel_comm q t s (q - r), su2Channel_comm q (q - t) s,
      show q - (q - r) = r by omega] at h
    exact h.symm

end Papers.arxiv_2407_21353
