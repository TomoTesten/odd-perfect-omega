import Opn.Soundness
import Opn.CertsK7V.T1
import Opn.CertsK7V.A6
import Opn.CertsK7V.A7
import Opn.CertsK7V.A8
import Opn.CertsK7V.A9
import Opn.CertsK7V.A10
import Opn.CertsK7V.A11
import Opn.CertsK7V.A12
import Opn.CertsK7V.A13

namespace Opn.Cert.CertsK7V.T1
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 7 st1 N := check_sound (allUnsat_cons un0 allUnsat_nil) c1 st1 ok1
theorem un2 : ∀ N, ¬ Sat 7 st2 N := check_sound (allUnsat_cons un1 allUnsat_nil) c2 st2 ok2
theorem un3 : ∀ N, ¬ Sat 7 st3 N := check_sound (allUnsat_cons un2 allUnsat_nil) c3 st3 ok3
theorem un4 : ∀ N, ¬ Sat 7 st4 N := check_sound (allUnsat_cons un3 allUnsat_nil) c4 st4 ok4
theorem un5 : ∀ N, ¬ Sat 7 st5 N := check_sound (allUnsat_cons un4 allUnsat_nil) c5 st5 ok5
theorem un6 : ∀ N, ¬ Sat 7 st6 N := check_sound (allUnsat_cons un5 allUnsat_nil) c6 st6 ok6
theorem un7 : ∀ N, ¬ Sat 7 st7 N := check_sound (allUnsat_cons un6 allUnsat_nil) c7 st7 ok7
theorem un8 : ∀ N, ¬ Sat 7 st8 N := check_sound (allUnsat_cons un7 allUnsat_nil) c8 st8 ok8
theorem un9 : ∀ N, ¬ Sat 7 st9 N := check_sound (allUnsat_cons un8 allUnsat_nil) c9 st9 ok9
theorem un10 : ∀ N, ¬ Sat 7 st10 N := check_sound (allUnsat_cons un9 allUnsat_nil) c10 st10 ok10
theorem un11 : ∀ N, ¬ Sat 7 st11 N := check_sound allUnsat_nil c11 st11 ok11
theorem un12 : ∀ N, ¬ Sat 7 st12 N := check_sound (allUnsat_cons un11 allUnsat_nil) c12 st12 ok12
theorem un13 : ∀ N, ¬ Sat 7 st13 N := check_sound (allUnsat_cons un12 allUnsat_nil) c13 st13 ok13
theorem un14 : ∀ N, ¬ Sat 7 st14 N := check_sound allUnsat_nil c14 st14 ok14
theorem un15 : ∀ N, ¬ Sat 7 st15 N := check_sound (allUnsat_cons un14 allUnsat_nil) c15 st15 ok15
theorem un16 : ∀ N, ¬ Sat 7 st16 N := check_sound allUnsat_nil c16 st16 ok16
theorem un17 : ∀ N, ¬ Sat 7 st17 N := check_sound (allUnsat_cons un16 allUnsat_nil) c17 st17 ok17
theorem un18 : ∀ N, ¬ Sat 7 st18 N := check_sound allUnsat_nil c18 st18 ok18
theorem un19 : ∀ N, ¬ Sat 7 st19 N := check_sound (allUnsat_cons un18 allUnsat_nil) c19 st19 ok19
theorem un20 : ∀ N, ¬ Sat 7 st20 N := check_sound allUnsat_nil c20 st20 ok20
theorem un21 : ∀ N, ¬ Sat 7 st21 N := check_sound allUnsat_nil c21 st21 ok21
theorem un22 : ∀ N, ¬ Sat 7 st22 N := check_sound allUnsat_nil c22 st22 ok22
theorem un23 : ∀ N, ¬ Sat 7 st23 N := check_sound allUnsat_nil c23 st23 ok23
theorem un24 : ∀ N, ¬ Sat 7 st24 N := check_sound allUnsat_nil c24 st24 ok24
theorem un25 : ∀ N, ¬ Sat 7 st25 N := check_sound allUnsat_nil c25 st25 ok25
theorem un26 : ∀ N, ¬ Sat 7 st26 N := check_sound allUnsat_nil c26 st26 ok26
theorem un27 : ∀ N, ¬ Sat 7 st27 N := check_sound allUnsat_nil c27 st27 ok27
theorem un28 : ∀ N, ¬ Sat 7 st28 N := check_sound allUnsat_nil c28 st28 ok28
theorem un29 : ∀ N, ¬ Sat 7 st29 N := check_sound allUnsat_nil c29 st29 ok29
theorem un30 : ∀ N, ¬ Sat 7 st30 N := check_sound allUnsat_nil c30 st30 ok30
theorem un31 : ∀ N, ¬ Sat 7 st31 N := check_sound allUnsat_nil c31 st31 ok31
theorem un32 : ∀ N, ¬ Sat 7 st32 N := check_sound (allUnsat_cons un31 allUnsat_nil) c32 st32 ok32
theorem un33 : ∀ N, ¬ Sat 7 st33 N := check_sound (allUnsat_cons un32 allUnsat_nil) c33 st33 ok33
theorem un34 : ∀ N, ¬ Sat 7 st34 N := check_sound (allUnsat_cons un33 allUnsat_nil) c34 st34 ok34
theorem un35 : ∀ N, ¬ Sat 7 st35 N := check_sound (allUnsat_cons un34 allUnsat_nil) c35 st35 ok35
theorem un36 : ∀ N, ¬ Sat 7 st36 N := check_sound (allUnsat_cons un35 allUnsat_nil) c36 st36 ok36
theorem un37 : ∀ N, ¬ Sat 7 st37 N := check_sound (allUnsat_cons un36 allUnsat_nil) c37 st37 ok37
theorem un38 : ∀ N, ¬ Sat 7 st38 N := check_sound (allUnsat_cons un37 allUnsat_nil) c38 st38 ok38
theorem un39 : ∀ N, ¬ Sat 7 st39 N := check_sound (allUnsat_cons un38 allUnsat_nil) c39 st39 ok39
theorem un40 : ∀ N, ¬ Sat 7 st40 N := check_sound (allUnsat_cons un39 allUnsat_nil) c40 st40 ok40
theorem un41 : ∀ N, ¬ Sat 7 st41 N := check_sound (allUnsat_cons un40 allUnsat_nil) c41 st41 ok41
theorem un42 : ∀ N, ¬ Sat 7 st42 N := check_sound (allUnsat_cons un41 allUnsat_nil) c42 st42 ok42
theorem un43 : ∀ N, ¬ Sat 7 st43 N := check_sound (allUnsat_cons un42 allUnsat_nil) c43 st43 ok43
theorem un44 : ∀ N, ¬ Sat 7 st44 N := check_sound (allUnsat_cons un43 allUnsat_nil) c44 st44 ok44
theorem un45 : ∀ N, ¬ Sat 7 st45 N := check_sound (allUnsat_cons un44 allUnsat_nil) c45 st45 ok45
theorem un46 : ∀ N, ¬ Sat 7 st46 N := check_sound (allUnsat_cons un45 allUnsat_nil) c46 st46 ok46
theorem un47 : ∀ N, ¬ Sat 7 st47 N := check_sound (allUnsat_cons un46 allUnsat_nil) c47 st47 ok47
theorem un48 : ∀ N, ¬ Sat 7 st48 N := check_sound (allUnsat_cons un47 allUnsat_nil) c48 st48 ok48
theorem un49 : ∀ N, ¬ Sat 7 st49 N := check_sound (allUnsat_cons un48 allUnsat_nil) c49 st49 ok49
theorem un50 : ∀ N, ¬ Sat 7 st50 N := check_sound (allUnsat_cons un49 allUnsat_nil) c50 st50 ok50
theorem un51 : ∀ N, ¬ Sat 7 st51 N := check_sound (allUnsat_cons un50 allUnsat_nil) c51 st51 ok51
theorem un52 : ∀ N, ¬ Sat 7 st52 N := check_sound (allUnsat_cons un51 allUnsat_nil) c52 st52 ok52
theorem un53 : ∀ N, ¬ Sat 7 st53 N := check_sound (allUnsat_cons un52 allUnsat_nil) c53 st53 ok53
theorem un54 : ∀ N, ¬ Sat 7 st54 N := check_sound (allUnsat_cons un53 allUnsat_nil) c54 st54 ok54
theorem un55 : ∀ N, ¬ Sat 7 st55 N := check_sound (allUnsat_cons un54 allUnsat_nil) c55 st55 ok55
theorem un56 : ∀ N, ¬ Sat 7 st56 N := check_sound (allUnsat_cons un55 allUnsat_nil) c56 st56 ok56
theorem un57 : ∀ N, ¬ Sat 7 st57 N := check_sound (allUnsat_cons un56 allUnsat_nil) c57 st57 ok57
theorem un58 : ∀ N, ¬ Sat 7 st58 N := check_sound (allUnsat_cons un57 allUnsat_nil) c58 st58 ok58
theorem un59 : ∀ N, ¬ Sat 7 st59 N := check_sound (allUnsat_cons un58 allUnsat_nil) c59 st59 ok59
theorem un60 : ∀ N, ¬ Sat 7 st60 N := check_sound (allUnsat_cons un59 allUnsat_nil) c60 st60 ok60
theorem un61 : ∀ N, ¬ Sat 7 st61 N := check_sound (allUnsat_cons un60 allUnsat_nil) c61 st61 ok61
theorem un62 : ∀ N, ¬ Sat 7 st62 N := check_sound (allUnsat_cons un61 allUnsat_nil) c62 st62 ok62
theorem un63 : ∀ N, ¬ Sat 7 st63 N := check_sound (allUnsat_cons un62 allUnsat_nil) c63 st63 ok63
theorem un64 : ∀ N, ¬ Sat 7 st64 N := check_sound (allUnsat_cons un63 allUnsat_nil) c64 st64 ok64
theorem un65 : ∀ N, ¬ Sat 7 st65 N := check_sound (allUnsat_cons un64 allUnsat_nil) c65 st65 ok65
theorem un66 : ∀ N, ¬ Sat 7 st66 N := check_sound (allUnsat_cons un65 allUnsat_nil) c66 st66 ok66
theorem un67 : ∀ N, ¬ Sat 7 st67 N := check_sound (allUnsat_cons un66 allUnsat_nil) c67 st67 ok67
theorem un68 : ∀ N, ¬ Sat 7 st68 N := check_sound (allUnsat_cons un67 allUnsat_nil) c68 st68 ok68
theorem un69 : ∀ N, ¬ Sat 7 st69 N := check_sound (allUnsat_cons un68 allUnsat_nil) c69 st69 ok69
theorem un70 : ∀ N, ¬ Sat 7 st70 N := check_sound (allUnsat_cons un69 allUnsat_nil) c70 st70 ok70
theorem un71 : ∀ N, ¬ Sat 7 st71 N := check_sound (allUnsat_cons un70 allUnsat_nil) c71 st71 ok71
theorem un72 : ∀ N, ¬ Sat 7 st72 N := check_sound (allUnsat_cons un71 allUnsat_nil) c72 st72 ok72
theorem un73 : ∀ N, ¬ Sat 7 st73 N := check_sound (allUnsat_cons un72 allUnsat_nil) c73 st73 ok73
theorem un74 : ∀ N, ¬ Sat 7 st74 N := check_sound (allUnsat_cons un73 allUnsat_nil) c74 st74 ok74
theorem un75 : ∀ N, ¬ Sat 7 st75 N := check_sound (allUnsat_cons un74 allUnsat_nil) c75 st75 ok75
theorem un76 : ∀ N, ¬ Sat 7 st76 N := check_sound (allUnsat_cons un75 allUnsat_nil) c76 st76 ok76
theorem un77 : ∀ N, ¬ Sat 7 st77 N := check_sound (allUnsat_cons un76 allUnsat_nil) c77 st77 ok77
theorem un78 : ∀ N, ¬ Sat 7 st78 N := check_sound (allUnsat_cons un77 allUnsat_nil) c78 st78 ok78
theorem un79 : ∀ N, ¬ Sat 7 st79 N := check_sound (allUnsat_cons un78 allUnsat_nil) c79 st79 ok79
theorem un80 : ∀ N, ¬ Sat 7 st80 N := check_sound (allUnsat_cons un79 allUnsat_nil) c80 st80 ok80
theorem un81 : ∀ N, ¬ Sat 7 st81 N := check_sound (allUnsat_cons un80 allUnsat_nil) c81 st81 ok81
theorem un82 : ∀ N, ¬ Sat 7 st82 N := check_sound (allUnsat_cons un81 allUnsat_nil) c82 st82 ok82
theorem un83 : ∀ N, ¬ Sat 7 st83 N := check_sound (allUnsat_cons un82 allUnsat_nil) c83 st83 ok83
theorem un84 : ∀ N, ¬ Sat 7 st84 N := check_sound (allUnsat_cons un83 allUnsat_nil) c84 st84 ok84
theorem un85 : ∀ N, ¬ Sat 7 st85 N := check_sound (allUnsat_cons un84 allUnsat_nil) c85 st85 ok85
theorem un86 : ∀ N, ¬ Sat 7 st86 N := check_sound (allUnsat_cons un85 allUnsat_nil) c86 st86 ok86
theorem un87 : ∀ N, ¬ Sat 7 st87 N := check_sound (allUnsat_cons un86 allUnsat_nil) c87 st87 ok87
theorem un88 : ∀ N, ¬ Sat 7 st88 N := check_sound (allUnsat_cons un87 allUnsat_nil) c88 st88 ok88
theorem un89 : ∀ N, ¬ Sat 7 st89 N := check_sound (allUnsat_cons un88 allUnsat_nil) c89 st89 ok89
theorem un90 : ∀ N, ¬ Sat 7 st90 N := check_sound (allUnsat_cons un23 (allUnsat_cons un24 (allUnsat_cons un25 (allUnsat_cons un26 (allUnsat_cons un27 (allUnsat_cons un28 (allUnsat_cons un29 (allUnsat_cons un30 (allUnsat_cons un89 allUnsat_nil))))))))) c90 st90 ok90
theorem un91 : ∀ N, ¬ Sat 7 st91 N := check_sound (allUnsat_cons un15 (allUnsat_cons un17 (allUnsat_cons un19 (allUnsat_cons un20 (allUnsat_cons un21 (allUnsat_cons un22 (allUnsat_cons un90 allUnsat_nil))))))) c91 st91 ok91
theorem un92 : ∀ N, ¬ Sat 7 st92 N := check_sound allUnsat_nil c92 st92 ok92
theorem un93 : ∀ N, ¬ Sat 7 st93 N := check_sound allUnsat_nil c93 st93 ok93
theorem un94 : ∀ N, ¬ Sat 7 st94 N := check_sound (allUnsat_cons un93 allUnsat_nil) c94 st94 ok94
theorem un95 : ∀ N, ¬ Sat 7 st95 N := check_sound (allUnsat_cons un94 allUnsat_nil) c95 st95 ok95
theorem un96 : ∀ N, ¬ Sat 7 st96 N := check_sound (allUnsat_cons un95 allUnsat_nil) c96 st96 ok96
theorem un97 : ∀ N, ¬ Sat 7 st97 N := check_sound (allUnsat_cons un96 allUnsat_nil) c97 st97 ok97
theorem un98 : ∀ N, ¬ Sat 7 st98 N := check_sound (allUnsat_cons un97 allUnsat_nil) c98 st98 ok98
theorem un99 : ∀ N, ¬ Sat 7 st99 N := check_sound (allUnsat_cons un98 allUnsat_nil) c99 st99 ok99
theorem un100 : ∀ N, ¬ Sat 7 st100 N := check_sound (allUnsat_cons un99 allUnsat_nil) c100 st100 ok100
theorem un101 : ∀ N, ¬ Sat 7 st101 N := check_sound allUnsat_nil c101 st101 ok101
theorem un102 : ∀ N, ¬ Sat 7 st102 N := check_sound (allUnsat_cons un101 allUnsat_nil) c102 st102 ok102
theorem un103 : ∀ N, ¬ Sat 7 st103 N := check_sound allUnsat_nil c103 st103 ok103
theorem un104 : ∀ N, ¬ Sat 7 st104 N := check_sound (allUnsat_cons un103 allUnsat_nil) c104 st104 ok104
theorem un105 : ∀ N, ¬ Sat 7 st105 N := check_sound allUnsat_nil c105 st105 ok105
theorem un106 : ∀ N, ¬ Sat 7 st106 N := check_sound allUnsat_nil c106 st106 ok106
theorem un107 : ∀ N, ¬ Sat 7 st107 N := check_sound (allUnsat_cons un106 allUnsat_nil) c107 st107 ok107
theorem un108 : ∀ N, ¬ Sat 7 st108 N := check_sound (allUnsat_cons un107 allUnsat_nil) c108 st108 ok108
theorem un109 : ∀ N, ¬ Sat 7 st109 N := check_sound (allUnsat_cons un108 allUnsat_nil) c109 st109 ok109
theorem un110 : ∀ N, ¬ Sat 7 st110 N := check_sound (allUnsat_cons un109 allUnsat_nil) c110 st110 ok110
theorem un111 : ∀ N, ¬ Sat 7 st111 N := check_sound (allUnsat_cons Opn.Cert.CertsK7V.T8.root_un (allUnsat_cons Opn.Cert.CertsK7V.T9.root_un (allUnsat_cons Opn.Cert.CertsK7V.T10.root_un allUnsat_nil))) c111 st111 ok111
theorem un112 : ∀ N, ¬ Sat 7 st112 N := check_sound (allUnsat_cons un104 (allUnsat_cons un105 (allUnsat_cons un110 (allUnsat_cons un111 (allUnsat_cons Opn.Cert.CertsK7V.T11.root_un allUnsat_nil))))) c112 st112 ok112
theorem un113 : ∀ N, ¬ Sat 7 st113 N := check_sound (allUnsat_cons un92 (allUnsat_cons un100 (allUnsat_cons un102 (allUnsat_cons un112 allUnsat_nil)))) c113 st113 ok113
theorem un114 : ∀ N, ¬ Sat 7 st114 N := check_sound (allUnsat_cons un10 (allUnsat_cons un13 (allUnsat_cons un91 (allUnsat_cons un113 (allUnsat_cons Opn.Cert.CertsK7V.T7.root_un (allUnsat_cons Opn.Cert.CertsK7V.T12.root_un (allUnsat_cons Opn.Cert.CertsK7V.T13.root_un allUnsat_nil))))))) c114 st114 ok114
theorem un115 : ∀ N, ¬ Sat 7 st115 N := check_sound (allUnsat_cons un114 (allUnsat_cons Opn.Cert.CertsK7V.T6.root_un allUnsat_nil)) c115 st115 ok115
theorem root_un : ∀ N, ¬ Sat 7 st115 N := un115

end Opn.Cert.CertsK7V.T1
