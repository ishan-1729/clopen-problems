import OrbitSound
import OrbitRun
namespace C30
set_option maxRecDepth 5000 in
theorem allTest : ∀ s, s < 1131 → testState s = true := by
  have h0 : ∀ s, s < 0 → testState s = true := by omega
  have h32 : ∀ s, s < 32 → testState s = true := extendTest checkedOrbit0 h0
  have h64 : ∀ s, s < 64 → testState s = true := extendTest checkedOrbit32 h32
  have h96 : ∀ s, s < 96 → testState s = true := extendTest checkedOrbit64 h64
  have h128 : ∀ s, s < 128 → testState s = true := extendTest checkedOrbit96 h96
  have h160 : ∀ s, s < 160 → testState s = true := extendTest checkedOrbit128 h128
  have h192 : ∀ s, s < 192 → testState s = true := extendTest checkedOrbit160 h160
  have h224 : ∀ s, s < 224 → testState s = true := extendTest checkedOrbit192 h192
  have h256 : ∀ s, s < 256 → testState s = true := extendTest checkedOrbit224 h224
  have h288 : ∀ s, s < 288 → testState s = true := extendTest checkedOrbit256 h256
  have h320 : ∀ s, s < 320 → testState s = true := extendTest checkedOrbit288 h288
  have h352 : ∀ s, s < 352 → testState s = true := extendTest checkedOrbit320 h320
  have h384 : ∀ s, s < 384 → testState s = true := extendTest checkedOrbit352 h352
  have h416 : ∀ s, s < 416 → testState s = true := extendTest checkedOrbit384 h384
  have h448 : ∀ s, s < 448 → testState s = true := extendTest checkedOrbit416 h416
  have h480 : ∀ s, s < 480 → testState s = true := extendTest checkedOrbit448 h448
  have h512 : ∀ s, s < 512 → testState s = true := extendTest checkedOrbit480 h480
  have h544 : ∀ s, s < 544 → testState s = true := extendTest checkedOrbit512 h512
  have h576 : ∀ s, s < 576 → testState s = true := extendTest checkedOrbit544 h544
  have h608 : ∀ s, s < 608 → testState s = true := extendTest checkedOrbit576 h576
  have h640 : ∀ s, s < 640 → testState s = true := extendTest checkedOrbit608 h608
  have h672 : ∀ s, s < 672 → testState s = true := extendTest checkedOrbit640 h640
  have h704 : ∀ s, s < 704 → testState s = true := extendTest checkedOrbit672 h672
  have h736 : ∀ s, s < 736 → testState s = true := extendTest checkedOrbit704 h704
  have h768 : ∀ s, s < 768 → testState s = true := extendTest checkedOrbit736 h736
  have h800 : ∀ s, s < 800 → testState s = true := extendTest checkedOrbit768 h768
  have h832 : ∀ s, s < 832 → testState s = true := extendTest checkedOrbit800 h800
  have h864 : ∀ s, s < 864 → testState s = true := extendTest checkedOrbit832 h832
  have h896 : ∀ s, s < 896 → testState s = true := extendTest checkedOrbit864 h864
  have h928 : ∀ s, s < 928 → testState s = true := extendTest checkedOrbit896 h896
  have h960 : ∀ s, s < 960 → testState s = true := extendTest checkedOrbit928 h928
  have h992 : ∀ s, s < 992 → testState s = true := extendTest checkedOrbit960 h960
  have h1024 : ∀ s, s < 1024 → testState s = true := extendTest checkedOrbit992 h992
  have h1056 : ∀ s, s < 1056 → testState s = true := extendTest checkedOrbit1024 h1024
  have h1088 : ∀ s, s < 1088 → testState s = true := extendTest checkedOrbit1056 h1056
  have h1120 : ∀ s, s < 1120 → testState s = true := extendTest checkedOrbit1088 h1088
  have h1131 : ∀ s, s < 1131 → testState s = true := extendTest checkedOrbit1120 h1120
  exact h1131
end C30
