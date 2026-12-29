// Forward-mode differentiation of the two-register recursion in F_p.
// Each row stores its value followed by partials in B1,A2,B2,... order.
// Input from audit.py. All dimensions and indices are checked there.
#include <cstdint>
#include <vector>
#include <iostream>
#include <algorithm>
using Word = std::uint64_t;
constexpr Word p = 1000003;
using namespace std;
int main() {
    int n, stages;
    if (!(cin >> n >> stages)) return 1;
    vector<vector<int>> ch(n);
    for (int i=0;i<n;++i) {
        int l; cin >> l;
        ch[i].resize(l);
        for (int &j : ch[i]) {cin >> j; if (j<0 || j>=i) return 2;}
    }
    int width = 2*stages;
    vector<Word> Z(n*width),V(n*width),q(width);
    for (int i=0;i<stages;++i) {
        Word a,b; cin >> a >> b;
        if (!cin || a>=p || b>=p || (!i && a)) return 3;
        int len = i ? 2*i : 1;
        // Children have smaller indices, so these reads use old stage data.
        for (int j=n-1;j>=0;--j) {
            Word *z=&Z[j*width], *v=&V[j*width];
            fill(q.begin(),q.begin()+len,0); q[0]=1;
            for (int c : ch[j]) {
                const Word *y=&Z[c*width];
                Word u=q[0], w=y[0];
                for (int k=1;k<len;k++) q[k]=(w*q[k]+u*y[k])%p;
                q[0]=(u*w)%p;
            }
            if(i) { v[len]=v[0]; z[len]=(b*v[0])%p; }
            for(int k=0;k<len;k++) {
                v[k]=(a*v[k]+q[k])%p;
                z[k]=(z[k]+b*v[k])%p;
            }
            z[2*i+1]=v[0];
        }
    }
    for(int j=0;j<n;j++)
        cout.write(reinterpret_cast<const char*>(&Z[j*width+1]),(width-1)*sizeof(Word));
    return cout ? 0 : 4;
}
