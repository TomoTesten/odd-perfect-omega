import Opn.Soundness
import Opn.CertsK7.T1
import Opn.CertsK7.A10
import Opn.CertsK7.A11
import Opn.CertsK7.A12
import Opn.CertsK7.A13
import Opn.CertsK7.A14
import Opn.CertsK7.A15
import Opn.CertsK7.A16
import Opn.CertsK7.A17

namespace Opn.Cert.CertsK7.T1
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
theorem un25 : ∀ N, ¬ Sat 7 st25 N := check_sound (allUnsat_cons un24 allUnsat_nil) c25 st25 ok25
theorem un26 : ∀ N, ¬ Sat 7 st26 N := check_sound (allUnsat_cons un25 allUnsat_nil) c26 st26 ok26
theorem un27 : ∀ N, ¬ Sat 7 st27 N := check_sound (allUnsat_cons un26 allUnsat_nil) c27 st27 ok27
theorem un28 : ∀ N, ¬ Sat 7 st28 N := check_sound (allUnsat_cons un27 allUnsat_nil) c28 st28 ok28
theorem un29 : ∀ N, ¬ Sat 7 st29 N := check_sound (allUnsat_cons un28 allUnsat_nil) c29 st29 ok29
theorem un30 : ∀ N, ¬ Sat 7 st30 N := check_sound (allUnsat_cons un29 allUnsat_nil) c30 st30 ok30
theorem un31 : ∀ N, ¬ Sat 7 st31 N := check_sound (allUnsat_cons un30 allUnsat_nil) c31 st31 ok31
theorem un32 : ∀ N, ¬ Sat 7 st32 N := check_sound (allUnsat_cons un31 allUnsat_nil) c32 st32 ok32
theorem un33 : ∀ N, ¬ Sat 7 st33 N := check_sound allUnsat_nil c33 st33 ok33
theorem un34 : ∀ N, ¬ Sat 7 st34 N := check_sound (allUnsat_cons un33 allUnsat_nil) c34 st34 ok34
theorem un35 : ∀ N, ¬ Sat 7 st35 N := check_sound (allUnsat_cons un34 allUnsat_nil) c35 st35 ok35
theorem un36 : ∀ N, ¬ Sat 7 st36 N := check_sound (allUnsat_cons un35 allUnsat_nil) c36 st36 ok36
theorem un37 : ∀ N, ¬ Sat 7 st37 N := check_sound (allUnsat_cons un36 allUnsat_nil) c37 st37 ok37
theorem un38 : ∀ N, ¬ Sat 7 st38 N := check_sound (allUnsat_cons un37 allUnsat_nil) c38 st38 ok38
theorem un39 : ∀ N, ¬ Sat 7 st39 N := check_sound allUnsat_nil c39 st39 ok39
theorem un40 : ∀ N, ¬ Sat 7 st40 N := check_sound (allUnsat_cons un39 allUnsat_nil) c40 st40 ok40
theorem un41 : ∀ N, ¬ Sat 7 st41 N := check_sound (allUnsat_cons un40 allUnsat_nil) c41 st41 ok41
theorem un42 : ∀ N, ¬ Sat 7 st42 N := check_sound (allUnsat_cons un41 allUnsat_nil) c42 st42 ok42
theorem un43 : ∀ N, ¬ Sat 7 st43 N := check_sound (allUnsat_cons un42 allUnsat_nil) c43 st43 ok43
theorem un44 : ∀ N, ¬ Sat 7 st44 N := check_sound (allUnsat_cons un43 allUnsat_nil) c44 st44 ok44
theorem un45 : ∀ N, ¬ Sat 7 st45 N := check_sound (allUnsat_cons Opn.Cert.CertsK7.T12.root_un (allUnsat_cons Opn.Cert.CertsK7.T13.root_un allUnsat_nil)) c45 st45 ok45
theorem un46 : ∀ N, ¬ Sat 7 st46 N := check_sound (allUnsat_cons un45 allUnsat_nil) c46 st46 ok46
theorem un47 : ∀ N, ¬ Sat 7 st47 N := check_sound (allUnsat_cons un46 allUnsat_nil) c47 st47 ok47
theorem un48 : ∀ N, ¬ Sat 7 st48 N := check_sound (allUnsat_cons un47 allUnsat_nil) c48 st48 ok48
theorem un49 : ∀ N, ¬ Sat 7 st49 N := check_sound (allUnsat_cons un48 allUnsat_nil) c49 st49 ok49
theorem un50 : ∀ N, ¬ Sat 7 st50 N := check_sound (allUnsat_cons un38 (allUnsat_cons un44 (allUnsat_cons un49 (allUnsat_cons Opn.Cert.CertsK7.T14.root_un allUnsat_nil)))) c50 st50 ok50
theorem un51 : ∀ N, ¬ Sat 7 st51 N := check_sound (allUnsat_cons un22 (allUnsat_cons un23 (allUnsat_cons un32 (allUnsat_cons un50 allUnsat_nil)))) c51 st51 ok51
theorem un52 : ∀ N, ¬ Sat 7 st52 N := check_sound (allUnsat_cons un15 (allUnsat_cons un17 (allUnsat_cons un19 (allUnsat_cons un20 (allUnsat_cons un21 (allUnsat_cons un51 allUnsat_nil)))))) c52 st52 ok52
theorem un53 : ∀ N, ¬ Sat 7 st53 N := check_sound (allUnsat_cons un10 (allUnsat_cons un13 (allUnsat_cons un52 (allUnsat_cons Opn.Cert.CertsK7.T15.root_un (allUnsat_cons Opn.Cert.CertsK7.T11.root_un (allUnsat_cons Opn.Cert.CertsK7.T16.root_un (allUnsat_cons Opn.Cert.CertsK7.T17.root_un allUnsat_nil))))))) c53 st53 ok53
theorem un54 : ∀ N, ¬ Sat 7 st54 N := check_sound (allUnsat_cons un53 (allUnsat_cons Opn.Cert.CertsK7.T10.root_un allUnsat_nil)) c54 st54 ok54
theorem root_un : ∀ N, ¬ Sat 7 st54 N := un54

end Opn.Cert.CertsK7.T1
