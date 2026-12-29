import CTBase
import PktRow33
import PktRow34
import PktRow35
import PktRow36
import PktRow37
import PktRow38
import PktRow39
import OrbitAll
import IBPCheck0
import IBPCheck14
import IBPCheck26

namespace C30

private theorem orbit (s : ℕ) (h : s < 1131) (m : Move) :
    expWalk (state s + step m) = expWalk (state (dest s m)) :=
  test_sound _ (allTest _ h) _

theorem raw : Raw Y := by
  intro i
  fin_cases i
  · exact row_correct orbit 0 d0 wid0 n0 data0 (by decide) check0
  · exact row_correct orbit 1 d1 wid1 n1 data1 (by decide) check1
  · exact row_correct orbit 2 d2 wid2 n2 data2 (by decide) check2
  · exact row_correct orbit 3 d3 wid3 n3 data3 (by decide) check3
  · exact row_correct orbit 4 d4 wid4 n4 data4 (by decide) check4
  · exact row_correct orbit 5 d5 wid5 n5 data5 (by decide) check5
  · exact row_correct orbit 6 d6 wid6 n6 data6 (by decide) check6
  · exact row_correct orbit 7 d7 wid7 n7 data7 (by decide) check7
  · exact row_correct orbit 8 d8 wid8 n8 data8 (by decide) check8
  · exact row_correct orbit 9 d9 wid9 n9 data9 (by decide) check9
  · exact row_correct orbit 10 d10 wid10 n10 data10 (by decide) check10
  · exact row_correct orbit 11 d11 wid11 n11 data11 (by decide) check11
  · exact row_correct orbit 12 d12 wid12 n12 data12 (by decide) check12
  · exact row_correct orbit 13 d13 wid13 n13 data13 (by decide) check13
  · exact row_correct orbit 14 d14 wid14 n14 data14 (by decide) check14
  · exact row_correct orbit 15 d15 wid15 n15 data15 (by decide) check15
  · exact row_correct orbit 16 d16 wid16 n16 data16 (by decide) check16
  · exact row_correct orbit 17 d17 wid17 n17 data17 (by decide) check17
  · exact row_correct orbit 18 d18 wid18 n18 data18 (by decide) check18
  · exact row_correct orbit 19 d19 wid19 n19 data19 (by decide) check19
  · exact row_correct orbit 20 d20 wid20 n20 data20 (by decide) check20
  · exact row_correct orbit 21 d21 wid21 n21 data21 (by decide) check21
  · exact row_correct orbit 22 d22 wid22 n22 data22 (by decide) check22
  · exact row_correct orbit 23 d23 wid23 n23 data23 (by decide) check23
  · exact row_correct orbit 24 d24 wid24 n24 data24 (by decide) check24
  · exact row_correct orbit 25 d25 wid25 n25 data25 (by decide) check25
  · exact row_correct orbit 26 d26 wid26 n26 data26 (by decide) check26
  · exact row_correct orbit 27 d27 wid27 n27 data27 (by decide) check27
  · exact row_correct orbit 28 d28 wid28 n28 data28 (by decide) check28
  · exact row_correct orbit 29 d29 wid29 n29 data29 (by decide) check29
  · exact row_correct orbit 30 d30 wid30 n30 data30 (by decide) check30
  · exact row_correct orbit 31 d31 wid31 n31 data31 (by decide) check31
  · exact row_correct orbit 32 d32 wid32 n32 data32 (by decide) check32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39

theorem scaled_system : Scaled (scaled Y) := scaled_raw Y raw

#print axioms raw
#print axioms scaled_system
#print axioms initial
#print axioms egf
end C30
