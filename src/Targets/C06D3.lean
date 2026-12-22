import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06B
import Targets.C06C
import BktEstimate.Impl.CollinearTriples.TripleCount

namespace Targets.C06D3

theorem verify_triple_count : Impl.CollinearTriples.TripleCount.Statement :=
  Impl.CollinearTriples.TripleCount.triple_count

end Targets.C06D3
