import LTSReverse.ShevelevAudit

namespace Shevelev

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
private theorem branch0 : audit (10^10) 14 2187 0 16384 0=true := by decide +kernel

private theorem branch1 : audit (10^10) 14 2187 729 4096 1365=true := by decide +kernel

private theorem branch2 : audit (10^10) 14 2187 1458 8192 5461=true := by decide +kernel

private theorem branch3 : audit (10^10) 15 729 0 4096 0=true := audit_branch branch0 branch1 branch2

private theorem branch4 : audit (10^10) 14 2187 243 2048 227=true := by decide +kernel

private theorem branch5 : audit (10^10) 14 2187 972 4096 1820=true := by decide +kernel

private theorem branch6 : audit (10^10) 14 2187 1701 1024 796=true := by decide +kernel

private theorem branch7 : audit (10^10) 15 729 243 1024 341=true := audit_branch branch4 branch5 branch6

private theorem branch8 : audit (10^10) 14 2187 486 8192 1820=true := by decide +kernel

private theorem branch9 : audit (10^10) 14 2187 1215 4096 2275=true := by decide +kernel

private theorem branch10 : audit (10^10) 14 2187 1944 2048 1820=true := by decide +kernel

private theorem branch11 : audit (10^10) 15 729 486 2048 1365=true := audit_branch branch8 branch9 branch10

private theorem branch12 : audit (10^10) 16 243 0 1024 0=true := audit_branch branch3 branch7 branch11

private theorem branch13 : audit (10^10) 15 729 81 256 28=true := by decide +kernel

private theorem branch14 : audit (10^10) 15 729 324 512 227=true := by decide +kernel

private theorem branch15 : audit (10^10) 14 2187 567 1024 265=true := by decide +kernel

private theorem branch16 : audit (10^10) 14 2187 1296 2048 1213=true := by decide +kernel

private theorem branch17 : audit (10^10) 14 2187 2025 4096 3792=true := by decide +kernel

private theorem branch18 : audit (10^10) 15 729 567 1024 796=true := audit_branch branch15 branch16 branch17

private theorem branch19 : audit (10^10) 16 243 81 256 85=true := audit_branch branch13 branch14 branch18

private theorem branch20 : audit (10^10) 14 2187 162 2048 151=true := by decide +kernel

private theorem branch21 : audit (10^10) 14 2187 891 4096 1668=true := by decide +kernel

private theorem branch22 : audit (10^10) 14 2187 1620 1024 758=true := by decide +kernel

private theorem branch23 : audit (10^10) 15 729 162 1024 227=true := audit_branch branch20 branch21 branch22

private theorem branch24 : audit (10^10) 15 729 405 512 284=true := by decide +kernel

private theorem branch25 : audit (10^10) 14 2187 648 4096 1213=true := by decide +kernel

private theorem branch26 : audit (10^10) 14 2187 1377 2048 1289=true := by decide +kernel

private theorem branch27 : audit (10^10) 14 2187 2106 8192 7888=true := by decide +kernel

private theorem branch28 : audit (10^10) 15 729 648 2048 1820=true := audit_branch branch25 branch26 branch27

private theorem branch29 : audit (10^10) 16 243 162 512 341=true := audit_branch branch23 branch24 branch28

private theorem branch30 : audit (10^10) 17 81 0 256 0=true := audit_branch branch12 branch19 branch29

private theorem branch31 : audit (10^10) 17 81 27 64 21=true := by decide +kernel

private theorem branch32 : audit (10^10) 16 243 54 128 28=true := by decide +kernel

private theorem branch33 : audit (10^10) 14 2187 135 4096 252=true := by decide +kernel

private theorem branch34 : audit (10^10) 14 2187 864 1024 404=true := by decide +kernel

private theorem branch35 : audit (10^10) 14 2187 1593 2048 1491=true := by decide +kernel

private theorem branch36 : audit (10^10) 15 729 135 1024 189=true := audit_branch branch33 branch34 branch35

private theorem branch37 : audit (10^10) 15 729 378 512 265=true := by decide +kernel

private theorem branch38 : audit (10^10) 14 2187 621 2048 581=true := by decide +kernel

private theorem branch39 : audit (10^10) 14 2187 1350 8192 5056=true := by decide +kernel

private theorem branch40 : audit (10^10) 14 2187 2079 4096 3893=true := by decide +kernel

private theorem branch41 : audit (10^10) 15 729 621 2048 1744=true := audit_branch branch38 branch39 branch40

private theorem branch42 : audit (10^10) 16 243 135 512 284=true := audit_branch branch36 branch37 branch41

private theorem branch43 : audit (10^10) 15 729 216 512 151=true := by decide +kernel

private theorem branch44 : audit (10^10) 14 2187 459 2048 429=true := by decide +kernel

private theorem branch45 : audit (10^10) 14 2187 1188 4096 2224=true := by decide +kernel

private theorem branch46 : audit (10^10) 14 2187 1917 1024 897=true := by decide +kernel

private theorem branch47 : audit (10^10) 15 729 459 1024 644=true := audit_branch branch44 branch45 branch46

private theorem branch48 : audit (10^10) 15 729 702 256 246=true := by decide +kernel

private theorem branch49 : audit (10^10) 16 243 216 256 227=true := audit_branch branch43 branch47 branch48

private theorem branch50 : audit (10^10) 17 81 54 128 85=true := audit_branch branch32 branch42 branch49

private theorem branch51 : audit (10^10) 18 27 0 64 0=true := audit_branch branch30 branch31 branch50

private theorem branch52 : audit (10^10) 18 27 9 16 5=true := by decide +kernel

private theorem branch53 : audit (10^10) 16 243 18 128 9=true := by decide +kernel

private theorem branch54 : audit (10^10) 15 729 99 512 69=true := by decide +kernel

private theorem branch55 : audit (10^10) 14 2187 342 8192 1280=true := by decide +kernel

private theorem branch56 : audit (10^10) 14 2187 1071 4096 2005=true := by decide +kernel

private theorem branch57 : audit (10^10) 14 2187 1800 2048 1685=true := by decide +kernel

private theorem branch58 : audit (10^10) 15 729 342 2048 960=true := audit_branch branch55 branch56 branch57

private theorem branch59 : audit (10^10) 14 2187 585 2048 547=true := by decide +kernel

private theorem branch60 : audit (10^10) 14 2187 1314 4096 2460=true := by decide +kernel

private theorem branch61 : audit (10^10) 14 2187 2043 1024 956=true := by decide +kernel

private theorem branch62 : audit (10^10) 15 729 585 1024 821=true := audit_branch branch59 branch60 branch61

private theorem branch63 : audit (10^10) 16 243 99 512 208=true := audit_branch branch54 branch58 branch62

private theorem branch64 : audit (10^10) 14 2187 180 4096 336=true := by decide +kernel

private theorem branch65 : audit (10^10) 14 2187 909 1024 425=true := by decide +kernel

private theorem branch66 : audit (10^10) 14 2187 1638 2048 1533=true := by decide +kernel

private theorem branch67 : audit (10^10) 15 729 180 1024 252=true := audit_branch branch64 branch65 branch66

private theorem branch68 : audit (10^10) 15 729 423 256 148=true := by decide +kernel

private theorem branch69 : audit (10^10) 15 729 666 512 467=true := by decide +kernel

private theorem branch70 : audit (10^10) 16 243 180 256 189=true := audit_branch branch67 branch68 branch69

private theorem branch71 : audit (10^10) 17 81 18 128 28=true := audit_branch branch53 branch63 branch70

private theorem branch72 : audit (10^10) 17 81 45 64 35=true := by decide +kernel

private theorem branch73 : audit (10^10) 17 81 72 32 28=true := by decide +kernel

private theorem branch74 : audit (10^10) 18 27 18 32 21=true := audit_branch branch71 branch72 branch73

private theorem branch75 : audit (10^10) 19 9 0 16 0=true := audit_branch branch51 branch52 branch74

private theorem branch76 : audit (10^10) 19 9 3 4 1=true := by decide +kernel

private theorem branch77 : audit (10^10) 19 9 6 8 5=true := by decide +kernel

private theorem branch78 : audit (10^10) 20 3 0 4 0=true := audit_branch branch75 branch76 branch77

private theorem branch79 : audit (10^10) 20 3 1 1 0=true := by decide +kernel

private theorem branch80 : audit (10^10) 20 3 2 2 1=true := by decide +kernel

private theorem branch81 : audit (10^10) 21 1 0 1 0=true := audit_branch branch78 branch79 branch80

theorem through_ten_billion (v : ℕ) (hv : v<10^10) : Reaches R 0 v :=
  converge_below branch81 v hv

end Shevelev

#print axioms Shevelev.through_ten_billion
