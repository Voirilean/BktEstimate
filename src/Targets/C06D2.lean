import BktEstimate.Specs.MainStatement
import Targets.C01
import Targets.C06B
import Targets.C06C
import BktEstimate.Impl.CollinearTriples.PopularLines

namespace Targets.C06D2

theorem verify_popular_lines : Impl.CollinearTriples.PopularLines.Statement :=
  Impl.CollinearTriples.PopularLines.popular_lines

end Targets.C06D2
