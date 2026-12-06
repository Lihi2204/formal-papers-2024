module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.Procedure

import Papers.arxiv_2406_06191.CertSoundness
import Papers.arxiv_2406_06191.CertPart01
import Papers.arxiv_2406_06191.CertPart02
import Papers.arxiv_2406_06191.CertPart03
import Papers.arxiv_2406_06191.CertPart04
import Papers.arxiv_2406_06191.CertPart05
import Papers.arxiv_2406_06191.CertPart06
import Papers.arxiv_2406_06191.CertPart07
import Papers.arxiv_2406_06191.CertPart08
import Papers.arxiv_2406_06191.CertPart09
import Papers.arxiv_2406_06191.CertPart10
import Papers.arxiv_2406_06191.CertPart11
import Papers.arxiv_2406_06191.CertPart12
import Papers.arxiv_2406_06191.CertPart13
import Papers.arxiv_2406_06191.CertPart14
import Papers.arxiv_2406_06191.CertPart15
import Papers.arxiv_2406_06191.CertPart16
import Papers.arxiv_2406_06191.CertPart17
import Papers.arxiv_2406_06191.CertPart18
import Papers.arxiv_2406_06191.CertPart19
import Papers.arxiv_2406_06191.CertPart20
import Papers.arxiv_2406_06191.CertPart21
import Papers.arxiv_2406_06191.CertPart22
import Papers.arxiv_2406_06191.CertPart23
import Papers.arxiv_2406_06191.CertPart24
import Papers.arxiv_2406_06191.CertPart25
import Papers.arxiv_2406_06191.CertPart26
import Papers.arxiv_2406_06191.CertPart27
import Papers.arxiv_2406_06191.CertPart28
import Papers.arxiv_2406_06191.CertPart29
import Papers.arxiv_2406_06191.CertPart30
import Papers.arxiv_2406_06191.CertPart31
import Papers.arxiv_2406_06191.CertPart32
import Papers.arxiv_2406_06191.CertPart33
import Papers.arxiv_2406_06191.CertPart34
import Papers.arxiv_2406_06191.CertPart35
import Papers.arxiv_2406_06191.CertPart36
import Papers.arxiv_2406_06191.CertPart37
import Papers.arxiv_2406_06191.CertPart38

/-!
# Theorem 1.3: Unconditional Solvability Uniqueness for `1 ≤ b ≤ 10000`

Assembles the kernel-checked Algorithm 1 range-search certificates (`CertPart01`..`CertPart38`,
proved via `by decide` with zero `native_decide`) together with `verifyNode_sound`, the diagonal
case `a = b` (`not_isSimultaneousSol_self`), and `b = 1`
(`not_isSimultaneousSol_of_isSquare_right`)
to establish Theorem 1.3 (`brun_range_atMostOneSolution`) unconditionally for all `1 ≤ b ≤ 10000`
and all `a ≥ b`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06191

/-- **Theorem 1.3**:
For all integers `1 ≤ b ≤ 10000` and all `a ≥ b`, the simultaneous Pell system `x^2 - a y^2 = 1`
and `z^2 - b x^2 = 1` has at most one solution `(x, y, z)` in positive integers. -/
theorem brun_range_atMostOneSolution :
    ∀ b a : ℕ, 1 ≤ b → b ≤ 10000 → b ≤ a → AtMostOneSolution a b := by
  intro b a hb1 hb10000 hba_le
  rcases eq_or_lt_of_le hba_le with rfl | hba
  · intro _ _ _ _ _ _ h₁ _
    exact absurd h₁ (not_isSimultaneousSol_self hb1)
  · rcases eq_or_lt_of_le hb1 with hb_eq1 | hb2
    · subst hb_eq1
      intro _ _ _ _ _ _ h₁ _
      exact absurd h₁ (not_isSimultaneousSol_of_isSquare_right le_rfl ⟨1, by norm_num⟩)
    · rcases le_or_gt b 4993 with _ | _
      · rcases le_or_gt b 2497 with _ | _
        · rcases le_or_gt b 1217 with _ | _
          · rcases le_or_gt b 577 with _ | _
            · rcases le_or_gt b 257 with _ | _
              · rcases le_or_gt b 129 with _ | _
                · rcases le_or_gt b 65 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_000_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_001_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 193 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_002_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_003_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 385 with _ | _
                · rcases le_or_gt b 321 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_004_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_005_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 449 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_006_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 513 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_007_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_008_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 897 with _ | _
              · rcases le_or_gt b 705 with _ | _
                · rcases le_or_gt b 641 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_009_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_010_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 769 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_011_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 833 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_012_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_013_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 1025 with _ | _
                · rcases le_or_gt b 961 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_014_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_015_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 1089 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_016_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 1153 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_017_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_018_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
          · rcases le_or_gt b 1857 with _ | _
            · rcases le_or_gt b 1537 with _ | _
              · rcases le_or_gt b 1345 with _ | _
                · rcases le_or_gt b 1281 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_019_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_020_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 1409 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_021_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 1473 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_022_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_023_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 1665 with _ | _
                · rcases le_or_gt b 1601 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_024_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_025_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 1729 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_026_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 1793 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_027_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_028_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 2177 with _ | _
              · rcases le_or_gt b 1985 with _ | _
                · rcases le_or_gt b 1921 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_029_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_030_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 2049 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_031_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 2113 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_032_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_033_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 2305 with _ | _
                · rcases le_or_gt b 2241 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_034_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_035_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 2369 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_036_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 2433 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_037_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_038_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
        · rcases le_or_gt b 3713 with _ | _
          · rcases le_or_gt b 3073 with _ | _
            · rcases le_or_gt b 2753 with _ | _
              · rcases le_or_gt b 2625 with _ | _
                · rcases le_or_gt b 2561 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_039_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_040_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 2689 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_041_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_042_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 2881 with _ | _
                · rcases le_or_gt b 2817 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_043_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_044_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 2945 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_045_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 3009 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_046_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_047_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 3393 with _ | _
              · rcases le_or_gt b 3201 with _ | _
                · rcases le_or_gt b 3137 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_048_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_049_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 3265 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_050_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 3329 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_051_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_052_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 3521 with _ | _
                · rcases le_or_gt b 3457 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_053_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_054_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 3585 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_055_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 3649 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_056_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_057_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
          · rcases le_or_gt b 4353 with _ | _
            · rcases le_or_gt b 4033 with _ | _
              · rcases le_or_gt b 3841 with _ | _
                · rcases le_or_gt b 3777 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_058_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_059_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 3905 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_060_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 3969 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_061_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_062_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 4161 with _ | _
                · rcases le_or_gt b 4097 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_063_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_064_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 4225 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_065_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 4289 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_066_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_067_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 4673 with _ | _
              · rcases le_or_gt b 4481 with _ | _
                · rcases le_or_gt b 4417 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_068_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_069_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 4545 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_070_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 4609 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_071_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_072_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 4801 with _ | _
                · rcases le_or_gt b 4737 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_073_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_074_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 4865 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_075_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 4929 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_076_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_077_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
      · rcases le_or_gt b 7489 with _ | _
        · rcases le_or_gt b 6209 with _ | _
          · rcases le_or_gt b 5569 with _ | _
            · rcases le_or_gt b 5249 with _ | _
              · rcases le_or_gt b 5121 with _ | _
                · rcases le_or_gt b 5057 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_078_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_079_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 5185 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_080_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_081_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 5377 with _ | _
                · rcases le_or_gt b 5313 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_082_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_083_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 5441 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_084_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 5505 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_085_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_086_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 5889 with _ | _
              · rcases le_or_gt b 5697 with _ | _
                · rcases le_or_gt b 5633 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_087_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_088_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 5761 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_089_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 5825 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_090_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_091_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 6017 with _ | _
                · rcases le_or_gt b 5953 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_092_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_093_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 6081 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_094_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 6145 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_095_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_096_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
          · rcases le_or_gt b 6849 with _ | _
            · rcases le_or_gt b 6529 with _ | _
              · rcases le_or_gt b 6337 with _ | _
                · rcases le_or_gt b 6273 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_097_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_098_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 6401 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_099_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 6465 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_100_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_101_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 6657 with _ | _
                · rcases le_or_gt b 6593 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_102_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_103_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 6721 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_104_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 6785 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_105_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_106_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 7169 with _ | _
              · rcases le_or_gt b 6977 with _ | _
                · rcases le_or_gt b 6913 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_107_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_108_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 7041 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_109_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 7105 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_110_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_111_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 7297 with _ | _
                · rcases le_or_gt b 7233 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_112_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_113_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 7361 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_114_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 7425 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_115_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_116_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
        · rcases le_or_gt b 8769 with _ | _
          · rcases le_or_gt b 8129 with _ | _
            · rcases le_or_gt b 7809 with _ | _
              · rcases le_or_gt b 7617 with _ | _
                · rcases le_or_gt b 7553 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_117_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_118_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 7681 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_119_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 7745 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_120_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_121_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 7937 with _ | _
                · rcases le_or_gt b 7873 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_122_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_123_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 8001 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_124_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 8065 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_125_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_126_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 8449 with _ | _
              · rcases le_or_gt b 8257 with _ | _
                · rcases le_or_gt b 8193 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_127_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_128_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 8321 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_129_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 8385 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_130_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_131_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 8577 with _ | _
                · rcases le_or_gt b 8513 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_132_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_133_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 8641 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_134_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 8705 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_135_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_136_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
          · rcases le_or_gt b 9409 with _ | _
            · rcases le_or_gt b 9089 with _ | _
              · rcases le_or_gt b 8897 with _ | _
                · rcases le_or_gt b 8833 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_137_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_138_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 8961 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_139_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 9025 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_140_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_141_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 9217 with _ | _
                · rcases le_or_gt b 9153 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_142_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_143_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 9281 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_144_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 9345 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_145_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_146_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
            · rcases le_or_gt b 9729 with _ | _
              · rcases le_or_gt b 9537 with _ | _
                · rcases le_or_gt b 9473 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_147_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_148_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 9601 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_149_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 9665 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_150_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_151_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
              · rcases le_or_gt b 9857 with _ | _
                · rcases le_or_gt b 9793 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_152_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · obtain ⟨_, hv⟩ := certChunk_153_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                · rcases le_or_gt b 9921 with _ | _
                  · obtain ⟨_, hv⟩ := certChunk_154_ok
                    exact verifyNode_sound hv b a (by omega)
                      (by omega) hb2 hb10000 hba
                  · rcases le_or_gt b 9985 with _ | _
                    · obtain ⟨_, hv⟩ := certChunk_155_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba
                    · obtain ⟨_, hv⟩ := certChunk_156_ok
                      exact verifyNode_sound hv b a (by omega)
                        (by omega) hb2 hb10000 hba

end Papers.arxiv_2406_06191
