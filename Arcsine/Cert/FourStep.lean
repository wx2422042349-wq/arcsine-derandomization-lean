import Arcsine.Basic

/-!
# 有理四步块 (214/125, 403/200, 1231/1000, 3479/500) 的一维不扩张证书

**本文件由 `scripts/gen_block_cert.py` 自动生成，请勿手改。**
每个叶子只有一条 `linear_combination`，其系数是 Python 端用精确算术（`Fraction`）
解线性规划得到的对偶 / Farkas 乘子；Lean 只做环恒等式与数值符号的核对。
-/

set_option maxHeartbeats 400000

namespace Arcsine.Cert

/-- 自动生成：27 个对偶证书叶子、14 个 Farkas 不可行叶子、40 次分支。 -/
theorem fourStep_upper (g : ℝ → ℝ)
    (hg : GradClass 0 1 g) (hg0 : g 0 = 0)
    (x0 x1 x2 x3 x4 : ℝ) (e0 : x0 = 1) (e1 : x1 = x0 - (214/125) * g x0) (e2 : x2 = x1 - (403/200) * g x1) (e3 : x3 = x2 - (1231/1000) * g x2) (e4 : x4 = x3 - (3479/500) * g x3) :
    x4 ≤ 1 := by
  have o0_1 : (0:ℝ) ≤ x0 := by rw [e0]; norm_num
  obtain ⟨p0_1, q0_1⟩ := hg 0 x0 o0_1
  rcases le_total 0 x1 with o0_2 | o2_0
  · obtain ⟨p0_2, q0_2⟩ := hg 0 x1 o0_2
    rcases le_total x0 x1 with o1_2 | o2_1
    · obtain ⟨p1_2, q1_2⟩ := hg x0 x1 o1_2
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (9427/4450) * p0_2 + (2943/712) * q1_2 + (1231/1000) * p3_1 + 1 * o4_0 + (-1) * e3 + (-1) * e2 + (2231/712) * e1 + (-1) * e0 + (-9427/4450) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (9427/4450) * p0_2 + (2943/712) * q1_2 + (1231/1000) * p3_1 + 1 * o4_0 + (-1) * e3 + (-1) * e2 + (2231/712) * e1 + (-1) * e0 + (-9427/4450) * hg0
              norm_num at hc
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        exfalso
        have hc : (1:ℝ) ≤ 0 := by
          linear_combination (6933/18067) * q0_1 + (50375/18067) * q1_2 + (25000/18067) * o3_0 + (-25000/18067) * e2 + (125/89) * e1 + (-1) * e0 + (6933/18067) * hg0
        norm_num at hc
    · obtain ⟨p2_1, q2_1⟩ := hg x1 x0 o2_1
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (139694247/100000000) * p0_2 + (2979/500) * q0_3 + (688149/500000) * q2_3 + (3479/500) * q4_0 + 1 * e4 + (-2979/500) * e3 + (688149/500000) * e2 + (-239694247/100000000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (214/125) * p0_1 + (403/200) * p0_2 + (1231/1000) * p0_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + (-2979/250) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (7384941/1181750) * q0_3 + (73631943/147718750) * p3_1 + (277324047/472700000) * p3_2 + (3479/500) * q4_0 + 1 * e4 + (-2979/500) * e3 + (688149/2363500) * e2 + (688149/2363500) * e1 + (688149/2363500) * e0 + (-1675351/2363500) * hg0
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination 1 * o3_0 + 1 * o1_3 + (-1) * e0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (231/1000) * q0_2 + (1231/1000) * q3_0 + (46893/403000) * o2_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (-231/2015) * e2 + (-3979/500) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (2979/500) * q0_2 + (3667149/500000) * p3_0 + (604737/201500) * o2_3 + (3479/500) * q4_0 + 1 * e4 + (-2979/500) * e3 + (-5958/2015) * e2 + (3167149/500000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (286979/904000) * q0_2 + (1672517/11300000) * p2_1 + (1231/1000) * q3_0 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (-231/1000) * e2 + (15631/180800) * e1 + (15631/180800) * e0 + (-7115877/904000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                exfalso
                have hc : (1:ℝ) ≤ 0 := by
                  linear_combination (860937/370063) * q0_1 + (465465/370063) * p2_1 + (1231000/370063) * q3_0 + (1000000/370063) * o1_4 + (1000000/370063) * e3 + (-231000/370063) * e2 + (-231000/370063) * e1 + (-1) * e0 + (-1) * hg0
                norm_num at hc
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  linear_combination (2979/500) * q0_2 + (3667149/1007500) * p3_0 + (3479/500) * q4_0 + (604737/201500) * o2_4 + 1 * e4 + (-5958/2015) * e3 + (-5958/2015) * e2 + (2659649/1007500) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  rcases le_total x2 x3 with o3_4 | o4_3
                  · obtain ⟨p3_4, q3_4⟩ := hg x2 x3 o3_4
                    linear_combination (3700911/1008412) * q0_2 + (21568953/12605150) * p2_1 + (8189/2231) * q4_0 + (3667149/1115500) * p3_4 + 1 * e4 + (-5958/2231) * e3 + (-5958/2231) * e2 + (1007895/1008412) * e1 + (1007895/1008412) * e0 + (-517/1008412) * hg0
                  · obtain ⟨p4_3, q4_3⟩ := hg x3 x2 o4_3
                    linear_combination (688149/500000) * p3_0 + 1 * q4_0 + (2979/500) * q4_3 + 1 * e4 + (-2979/500) * e3 + (188149/500000) * hg0
  · obtain ⟨p2_0, q2_0⟩ := hg x1 0 o2_0
    rcases le_total x0 x1 with o1_2 | o2_1
    · obtain ⟨p1_2, q1_2⟩ := hg x0 x1 o1_2
      exfalso
      have hc : (1:ℝ) ≤ 0 := by
        linear_combination 1 * o2_0 + 1 * o1_2 + (-1) * e0
      norm_num at hc
    · obtain ⟨p2_1, q2_1⟩ := hg x1 x0 o2_1
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination (43442/6933) * q0_1 + (50375/6933) * q2_0 + (25000/6933) * o1_3 + (25000/6933) * e2 + (-25375/6933) * e1 + (-1) * e0 + (-1) * hg0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (50375/68442) * q2_0 + (20405051/34221000) * p0_3 + (21721/34221) * q3_1 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (12500/34221) * e2 + (-25375/68442) * e1 + (18067/68442) * e0 + (-94567423/11407000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (14947284429/6250000000) * q0_1 + (277324047/100000000) * q2_0 + (3667149/500000) * q0_3 + (3479/500) * q4_0 + 1 * e4 + (-2979/500) * e3 + (688149/500000) * e2 + (-139694247/100000000) * e1 + (12432787983/12500000000) * e0 + (-67212017/12500000000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination 1 * q2_0 + (1231/1000) * p0_3 + (203/403) * o3_2 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (200/403) * e2 + (-9189/1000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (688149/500000) * q2_0 + (3667149/500000) * q0_3 + (139694247/201500000) * o3_2 + (3479/500) * q4_0 + 1 * e4 + (-2979/500) * e3 + (688149/1007500) * e2 + (-1) * hg0
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination (43442/6933) * q0_1 + (50375/6933) * q2_0 + (25000/6933) * o1_3 + (25000/6933) * e2 + (-25375/6933) * e1 + (-1) * e0 + (-1) * hg0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (16478/125625) * q0_1 + (1082/1005) * q3_0 + (31031/201000) * p2_3 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (-77/1005) * e2 + (-77/1005) * e1 + (6853/125625) * e0 + (-3971483/502500) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                exfalso
                have hc : (1:ℝ) ≤ 0 := by
                  linear_combination (49434/104441) * q0_1 + (465465/835528) * p2_0 + (153875/104441) * q3_0 + (125000/104441) * o1_4 + (125000/104441) * e3 + (-28875/104441) * e2 + (-28875/104441) * e1 + (-1) * e0 + (-370063/835528) * hg0
                norm_num at hc
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  rcases le_total x2 x3 with o3_4 | o4_3
                  · obtain ⟨p3_4, q3_4⟩ := hg x2 x3 o3_4
                    linear_combination (637506/265375) * q0_1 + (5102/2123) * q4_0 + (1200537/424600) * p2_4 + (3667149/2123000) * p3_4 + 1 * e4 + (-2979/2123) * e3 + (-2979/2123) * e2 + (-2979/2123) * e1 + (265131/265375) * e0 + (-244/265375) * hg0
                  · obtain ⟨p4_3, q4_3⟩ := hg x3 x2 o4_3
                    linear_combination (688149/500000) * p3_0 + 1 * q4_0 + (2979/500) * q4_3 + 1 * e4 + (-2979/500) * e3 + (188149/500000) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  linear_combination (604737/100000) * p2_0 + (3667149/500000) * p3_0 + 1 * q4_0 + (2979/500) * q4_2 + 1 * e4 + (-2979/500) * e3 + (-2979/500) * e2 + (3095417/250000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (46893/200000) * p2_0 + 1 * q3_0 + (231/1000) * q3_2 + (3479/500) * p0_4 + 1 * e4 + 1 * e3 + (-231/1000) * e2 + (-1544707/200000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                exfalso
                have hc : (1:ℝ) ≤ 0 := by
                  linear_combination (49434/104441) * q0_1 + (465465/835528) * p2_0 + (153875/104441) * q3_0 + (125000/104441) * o1_4 + (125000/104441) * e3 + (-28875/104441) * e2 + (-28875/104441) * e1 + (-1) * e0 + (-370063/835528) * hg0
                norm_num at hc
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  linear_combination (5958/2015) * o3_2 + 1 * q4_0 + (2979/500) * p2_4 + 1 * e4 + (-5958/2015) * e2 + (-1) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  linear_combination (604737/100000) * p2_0 + (3667149/500000) * p3_0 + 1 * q4_0 + (2979/500) * q4_2 + 1 * e4 + (-2979/500) * e3 + (-2979/500) * e2 + (3095417/250000) * hg0

/-- 自动生成：35 个对偶证书叶子、12 个 Farkas 不可行叶子、46 次分支。 -/
theorem fourStep_lower (g : ℝ → ℝ)
    (hg : GradClass 0 1 g) (hg0 : g 0 = 0)
    (x0 x1 x2 x3 x4 : ℝ) (e0 : x0 = 1) (e1 : x1 = x0 - (214/125) * g x0) (e2 : x2 = x1 - (403/200) * g x1) (e3 : x3 = x2 - (1231/1000) * g x2) (e4 : x4 = x3 - (3479/500) * g x3) :
    -1 ≤ x4 := by
  have o0_1 : (0:ℝ) ≤ x0 := by rw [e0]; norm_num
  obtain ⟨p0_1, q0_1⟩ := hg 0 x0 o0_1
  rcases le_total 0 x1 with o0_2 | o2_0
  · obtain ⟨p0_2, q0_2⟩ := hg 0 x1 o0_2
    rcases le_total x0 x1 with o1_2 | o2_1
    · obtain ⟨p1_2, q1_2⟩ := hg x0 x1 o1_2
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (93093/200000) * p0_2 + (974191/214000) * o1_2 + (1231/1000) * q1_3 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (231/1000) * e2 + (8189/1712) * e1 + (-1) * e0 + (-93093/200000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (93093/200000) * p0_2 + (974191/214000) * o1_2 + (1231/1000) * q1_3 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (231/1000) * e2 + (8189/1712) * e1 + (-1) * e0 + (-93093/200000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (105829/21400) * o1_2 + (403/200) * q1_2 + (1231/1000) * p3_1 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (-1) * e2 + (2551/428) * e1 + (-1) * e0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (9427/4450) * p0_2 + (2943/712) * q1_2 + (1231/1000) * p3_1 + 1 * o4_0 + (-1) * e3 + (-1) * e2 + (2231/712) * e1 + (-1) * e0 + (-9427/4450) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (105829/21400) * o1_2 + (403/200) * q1_2 + (1231/1000) * p3_1 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (-1) * e2 + (2551/428) * e1 + (-1) * e0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (9427/4450) * p0_2 + (2943/712) * q1_2 + (1231/1000) * p3_1 + 1 * o4_0 + (-1) * e3 + (-1) * e2 + (2231/712) * e1 + (-1) * e0 + (-9427/4450) * hg0
              norm_num at hc
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        exfalso
        have hc : (1:ℝ) ≤ 0 := by
          linear_combination (6933/18067) * q0_1 + (50375/18067) * q1_2 + (25000/18067) * o3_0 + (-25000/18067) * e2 + (125/89) * e1 + (-1) * e0 + (6933/18067) * hg0
        norm_num at hc
    · obtain ⟨p2_1, q2_1⟩ := hg x1 x0 o2_1
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (3300167/342400) * p0_2 + (974191/214000) * o1_3 + (1231/1000) * q1_3 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (8189/1712) * e2 + (8189/1712) * e1 + (-1) * e0 + (-3300167/342400) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                linear_combination (3300167/342400) * p0_2 + (974191/214000) * o1_3 + (1231/1000) * q1_3 + (3479/500) * p4_1 + (-1) * e4 + (-1) * e3 + (8189/1712) * e2 + (8189/1712) * e1 + (-1) * e0 + (-3300167/342400) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              exfalso
              have hc : (1:ℝ) ≤ 0 := by
                linear_combination (104441/20559) * q0_1 + (2015/712) * p0_2 + (153875/20559) * q1_3 + (125000/20559) * o4_0 + (-125000/20559) * e3 + (125/89) * e2 + (125/89) * e1 + (-1) * e0 + (370063/164472) * hg0
              norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  linear_combination (604737/100000) * p0_2 + (3667149/500000) * p0_3 + 1 * q0_4 + (2979/500) * q2_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (-3095417/250000) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  linear_combination (5958/2015) * o2_3 + 1 * q0_4 + (2979/500) * p4_2 + (-1) * e4 + (5958/2015) * e2 + 1 * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (46893/200000) * p0_2 + 1 * q0_3 + (231/1000) * q2_3 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (231/1000) * e2 + (1544707/200000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                linear_combination (202631/62500) * p0_1 + (1200537/100000) * p0_2 + (3667149/500000) * p0_3 + (3479/500) * q1_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (2979/500) * e1 + (-1) * e0 + (-5645441/250000) * hg0
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  linear_combination (604737/100000) * p0_2 + (3667149/500000) * p0_3 + 1 * q0_4 + (2979/500) * q2_4 + (-1) * e4 + (2979/500) * e3 + (2979/500) * e2 + (-3095417/250000) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  rcases le_total x2 x3 with o3_4 | o4_3
                  · obtain ⟨p3_4, q3_4⟩ := hg x2 x3 o3_4
                    linear_combination (688149/500000) * p0_3 + 1 * q0_4 + (2979/500) * q3_4 + (-1) * e4 + (2979/500) * e3 + (-188149/500000) * hg0
                  · obtain ⟨p4_3, q4_3⟩ := hg x3 x2 o4_3
                    linear_combination 2 * q0_4 + (214/125) * p4_1 + (403/200) * p4_2 + (1231/1000) * p4_3 + (-1) * e4 + 1 * e3 + 1 * e2 + 1 * e1 + 1 * e0 + 2 * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (4958/4727) * q0_3 + (49434/590875) * p3_1 + (93093/945400) * p3_2 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (231/4727) * e2 + (231/4727) * e1 + (231/4727) * e0 + (18924233/2363500) * hg0
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination 1 * o3_0 + 1 * o1_3 + (-1) * e0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (688149/500000) * q0_2 + (3667149/500000) * q3_0 + (139694247/201500000) * o2_3 + (3479/500) * q0_4 + (-1) * e4 + (2979/500) * e3 + (-688149/1007500) * e2 + 1 * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination 1 * q0_2 + (1231/1000) * p3_0 + (203/403) * o2_3 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (-200/403) * e2 + (9189/1000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (854910441/452000000) * q0_2 + (4982428143/5650000000) * p2_1 + (3667149/500000) * q3_0 + (3479/500) * q0_4 + (-1) * e4 + (2979/500) * e3 + (-688149/500000) * e2 + (46564749/90400000) * e1 + (46564749/90400000) * e0 + (136964749/90400000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (3727/2712) * q0_2 + (21721/33900) * p2_1 + (1231/1000) * p3_0 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (-1) * e2 + (1015/2712) * e1 + (1015/2712) * e0 + (1620973/169500) * hg0
  · obtain ⟨p2_0, q2_0⟩ := hg x1 0 o2_0
    rcases le_total x0 x1 with o1_2 | o2_1
    · obtain ⟨p1_2, q1_2⟩ := hg x0 x1 o1_2
      exfalso
      have hc : (1:ℝ) ≤ 0 := by
        linear_combination 1 * o2_0 + 1 * o1_2 + (-1) * e0
      norm_num at hc
    · obtain ⟨p2_1, q2_1⟩ := hg x1 x0 o2_1
      rcases le_total 0 x2 with o0_3 | o3_0
      · obtain ⟨p0_3, q0_3⟩ := hg 0 x2 o0_3
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination (43442/6933) * q0_1 + (50375/6933) * q2_0 + (25000/6933) * o1_3 + (25000/6933) * e2 + (-25375/6933) * e1 + (-1) * e0 + (-1) * hg0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              rcases le_total x0 x3 with o1_4 | o4_1
              · obtain ⟨p1_4, q1_4⟩ := hg x0 x3 o1_4
                exfalso
                have hc : (1:ℝ) ≤ 0 := by
                  linear_combination 1 * o2_0 + (24717/62500) * p0_3 + (214/125) * q3_1 + (214/125) * o1_4 + (214/125) * e3 + (-1) * e1 + (-1) * e0 + (-24717/62500) * hg0
                norm_num at hc
              · obtain ⟨p4_1, q4_1⟩ := hg x3 x0 o4_1
                rcases le_total x1 x3 with o2_4 | o4_2
                · obtain ⟨p2_4, q2_4⟩ := hg x1 x3 o2_4
                  rcases le_total x2 x3 with o3_4 | o4_3
                  · obtain ⟨p3_4, q3_4⟩ := hg x2 x3 o3_4
                    linear_combination (688149/500000) * p0_3 + 1 * q0_4 + (2979/500) * q3_4 + (-1) * e4 + (2979/500) * e3 + (-188149/500000) * hg0
                  · obtain ⟨p4_3, q4_3⟩ := hg x3 x2 o4_3
                    linear_combination (150067125/54626051) * q2_0 + (129413718/54626051) * q3_1 + (258514769/54626051) * q0_4 + (60786646929/27313025500) * p4_3 + (-1) * e4 + (203888718/54626051) * e3 + (74475000/54626051) * e2 + (-75592125/54626051) * e1 + (53821593/54626051) * e0 + (108447644/54626051) * hg0
                · obtain ⟨p4_2, q4_2⟩ := hg x3 x1 o4_2
                  linear_combination (2979/500) * q2_0 + (3667149/1007500) * p0_3 + (3479/500) * q0_4 + (604737/201500) * o4_2 + (-1) * e4 + (5958/2015) * e3 + (5958/2015) * e2 + (-2659649/1007500) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (5017551/12500000) * q0_1 + (93093/200000) * q2_0 + (1231/1000) * q0_3 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (231/1000) * e2 + (-46893/200000) * e1 + (4173477/25000000) * e0 + (203123477/25000000) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (2979/500) * q2_0 + (3667149/500000) * p0_3 + (604737/201500) * o3_2 + (3479/500) * q0_4 + (-1) * e4 + (2979/500) * e3 + (5958/2015) * e2 + (-3167149/500000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (231/1000) * q2_0 + (1231/1000) * q0_3 + (46893/403000) * o3_2 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (231/2015) * e2 + (3979/500) * hg0
      · obtain ⟨p3_0, q3_0⟩ := hg x2 0 o3_0
        rcases le_total x0 x2 with o1_3 | o3_1
        · obtain ⟨p1_3, q1_3⟩ := hg x0 x2 o1_3
          exfalso
          have hc : (1:ℝ) ≤ 0 := by
            linear_combination (43442/6933) * q0_1 + (50375/6933) * q2_0 + (25000/6933) * o1_3 + (25000/6933) * e2 + (-25375/6933) * e1 + (-1) * e0 + (-1) * hg0
          norm_num at hc
        · obtain ⟨p3_1, q3_1⟩ := hg x2 x0 o3_1
          rcases le_total x1 x2 with o2_3 | o3_2
          · obtain ⟨p2_3, q2_3⟩ := hg x1 x2 o2_3
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (8181327/10468750) * q0_1 + (537213/83750) * q3_0 + (30813783/33500000) * p2_3 + (3479/500) * q0_4 + (-1) * e4 + (2979/500) * e3 + (-76461/167500) * e2 + (-76461/167500) * e1 + (6805029/20937500) * e0 + (27742529/20937500) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (214/125) * q0_1 + (403/200) * p2_0 + (1231/1000) * p3_0 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (-1) * e2 + (-1) * e1 + (89/125) * e0 + (2979/250) * hg0
          · obtain ⟨p3_2, q3_2⟩ := hg x2 x1 o3_2
            rcases le_total 0 x3 with o0_4 | o4_0
            · obtain ⟨p0_4, q0_4⟩ := hg 0 x3 o0_4
              linear_combination (139694247/100000000) * p2_0 + (2979/500) * q3_0 + (688149/500000) * q3_2 + (3479/500) * q0_4 + (-1) * e4 + (2979/500) * e3 + (-688149/500000) * e2 + (239694247/100000000) * hg0
            · obtain ⟨p4_0, q4_0⟩ := hg x3 0 o4_0
              linear_combination (214/125) * q0_1 + (403/200) * p2_0 + (1231/1000) * p3_0 + (3479/500) * p4_0 + (-1) * e4 + (-1) * e3 + (-1) * e2 + (-1) * e1 + (89/125) * e0 + (2979/250) * hg0

end Arcsine.Cert
