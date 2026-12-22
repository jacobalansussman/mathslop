import Statement
import EntropyCover

universe u v

theorem checkedReference38 : Reference38.{u,v} := by
  intro I G fi di ag dg A B C w ha hb hn hc
  obtain ⟨Y,ys,ny,h⟩ := EntropyCover.conjecture38 A B ha hb C w hn hc
  exact ⟨Y,ny,ys,h⟩

#print Reference38
#print axioms checkedReference38
